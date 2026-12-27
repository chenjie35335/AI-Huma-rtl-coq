From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutPc
 HumaDutStateNextRefine HumaDutStateNextOverwrite HumaDutStateNextCollision
 HumaDutArb HumaDutArbWriter HumaDutArbHistory HumaDutArbResults HumaDutArbReplay HumaDutPrfWriter.
From Huma Require Import HumaDutArbExec HumaDutArbInteger HumaDutArbIssue HumaDutArbProducer
 HumaDutExLoadReplay HumaDutExLoadResponse HumaDutExLoadPackets HumaDutExLoadFinal HumaDutExLoadPaths
 HumaDutWbRob HumaDutWbRobPacket.
Module StateNextProducer.
Definition int_result st n a z :=
  exists w l route, In (w,(l,route)) WbRob.mapping /\ WbRobPacket.sent st w = true /\
    WbRob.regtag st w = a /\ Z.to_nat (WbRob.rob_idx st w) = n /\ ArbInteger.result st route = z.
Definition mem_result st n a z :=
  exists c s p, In (c,s) (List.combine ExLoadPaths.channels ExLoadFinal.sources) /\
    ExLoadReplay.hit st a c s = true /\ ExLoadPackets.route st c (fst s) = Some p /\
    ExLoadResponse.blocked st p = false /\ pick st 7 (ExLoadResponse.preg p) = a /\
    Z.to_nat (pick st 7 (ExLoadResponse.number p)) = n /\ ExLoadFinal.response st c s = z.
Definition issued st n a z := int_result st n a z \/ mem_result st n a z.
Lemma slice x o : (Z.to_nat (bitSlice x o (o+7)) < 128)%nat.
Proof.
  pose proof (bitSlice_bounds o (o+7) x) as B.
  replace (Z.max 0 (o+7-o)) with 7 in B by lia. lia.
Qed.
Lemma bound st n a z : issued st n a z -> (n<128)%nat.
Proof.
  intros [(w & l & q & _ & _ & _ & <- & _)|(c & s & p & _ & _ & _ & _ & _ & <- & _)].
  - exact (slice (word st (id (WbRob.packet w))) 101).
  - unfold ExLoadResponse.number,ExLoadResponse.part. destruct (ExLoadResponse.is_load p);
     [exact (slice (word st (id (ExLoadResponse.entry p))) 178)|
      exact (slice (word st (id (ExLoadResponse.entry p))) 38)].
Qed.
Lemma lanes l route :
  In (l,route) (List.combine (skipn 4 ArbIssue.lanes) (skipn 4 ArbExec.routes)) ->
  exists w, In (w,(l,route)) WbRob.mapping.
Proof.
  change (In (l,route) (map snd WbRob.mapping) -> exists w, In (w,(l,route)) WbRob.mapping).
  intro I. apply in_map_iff in I as [[w p] [E T]]. change (p=(l,route)) in E. subst p. now exists w.
Qed.
Local Opaque ArbIssue.lanes ArbExec.routes WbRob.mapping ExLoadPaths.channels ExLoadFinal.sources.
Lemma alu st a z ls rs :
  In z (ArbResults.outputs_of st a ls rs) ->
  exists l r, In (l,r) (List.combine ls rs) /\ ArbResults.hit st a l r = true /\
    ArbInteger.result st r = z.
Proof.
  induction ls as [|l ls IH] in rs |- *;destruct rs as [|r rs];try contradiction.
  cbn [ArbResults.outputs_of]. destruct (ArbResults.hit st a l r) eqn:E.
  - intros [D|I];[exists l,r;split;[now left|auto]|].
    destruct (IH _ I) as (u & v & K & Q). exists u,v. split;[now right|exact Q].
  - intro I. destruct (IH _ I) as (u & v & K & Q). exists u,v. split;[now right|exact Q].
Qed.
Lemma load st a z cs ss :
  In z (ExLoadReplay.outputs st a cs ss) ->
  exists c s, In (c,s) (List.combine cs ss) /\ ExLoadReplay.hit st a c s = true /\
    ExLoadFinal.response st c s = z.
Proof.
  induction cs as [|c cs IH] in ss |- *;destruct ss as [|s ss];try contradiction.
  cbn [ExLoadReplay.outputs]. destruct (ExLoadReplay.hit st a c s) eqn:E.
  - intros [D|I];[exists c,s;split;[now left|auto]|].
    destruct (IH _ I) as (u & v & K & Q). exists u,v. split;[now right|exact Q].
  - intro I. destruct (IH _ I) as (u & v & K & Q). exists u,v. split;[now right|exact Q].
Qed.
Theorem origin start env snapshots k a z :
  DutTrace.legal start env snapshots k -> a<>0 ->
  let st := fst (snapshots k) in
  In z (ArbResults.results st a) -> exists n, issued st n a z.
Proof.
  intros L A. cbv zeta. rewrite (ExLoadReplay.replace_results _ _ _ _ a L).
  intro I. apply in_app_iff in I as [I|I].
  - destruct (load _ _ _ _ _ I) as (c & s & M & E & V).
    pose proof E as D. unfold ExLoadReplay.hit in D.
    apply andb_true_iff in D as [_ D]. apply Z.eqb_eq in D.
    unfold ExLoadPackets.chosen in D.
    destruct (ExLoadPackets.route _ _ _) as [p|] eqn:P;[|congruence].
    unfold ExLoadResponse.target_tag in D.
    destruct (ExLoadResponse.blocked _ _) eqn:B;[congruence|].
    eexists. right. exists c,s,p. repeat split;first [exact M|exact E|exact P|exact B|exact D|exact V|reflexivity].
  - destruct (alu _ _ _ _ _ I) as (l & r & M & E & V).
    destruct (lanes _ _ M) as [w W].
    destruct (Frame.at_edge _ _ _ _ L) as [d H].
    rewrite (WbRobPacket.route _ _ _ _ _ _ H W) in E.
    apply andb_true_iff in E as [T G]. apply Z.eqb_eq in G.
    eexists. left. exists w,l,r. exact (conj W (conj T (conj G (conj eq_refl V)))).
Qed.
Lemma changed xs old :
  xs<>[] -> old <> fold_right Z.lor 0 xs -> exists z, In z xs /\ z<>old.
Proof.
  intros N D. destruct (existsb (fun z => negb (z =? old)) xs) eqn:E.
  - apply existsb_exists in E as [z [I V]]. apply negb_true_iff in V. apply Z.eqb_neq in V. now exists z.
  - assert (All : forall z, In z xs -> z = old).
    { intros z Z. destruct (Z.eq_dec z old) as [Q|Q];[exact Q|].
      assert (X : existsb (fun z => negb (z =? old)) xs = true).
      { apply existsb_exists. exists z. split;[exact Z|]. now rewrite (proj2 (Z.eqb_neq _ _) Q). }
      congruence. }
    pose proof (ArbProducer.same_value _ _ N All) as Eq.
    destruct xs;[contradiction|]. cbn [ArbIssue.union] in Eq. injection Eq as F. exfalso;apply D;symmetry;exact F.
Qed.
End StateNextProducer.
