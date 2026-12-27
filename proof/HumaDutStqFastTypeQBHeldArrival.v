From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import LoadLogic ReadZero.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutWbRobRetained.
From Huma Require Import HumaDutWbRobEdge HumaDutRobDoneIndex.
From Huma Require Import HumaDutMatchExtract HumaDutStqWrite HumaDutWbRobEnqueue
 HumaDutRobDoneEnqueue.

From Huma Require Import HumaDutCsrIrq.

From Huma Require Import HumaDutStq HumaDutStqWrite HumaDutRobDoneTally HumaDutRobDoneSend.
From Huma Require Import HumaDutGprIqCount HumaDutGprIqCompare HumaDutGprIqSelect
 HumaDutGprOpIqRoute HumaDutGprIqLayout HumaDutGprIqExclusive HumaDutGprIqRequest
 HumaDutGprIqDispatch HumaDutGprIqGrant.
From Huma Require Import HumaDutCsrPathRowHistory HumaDutCsrPathRowLaunch HumaDutCsrPathRowRead HumaDutCsrPathRowDispatch
 HumaDutCsrPathDispatch HumaDutCsrPathIq HumaDutCsrPathIqFf HumaDutRobDoneDispatch HumaDutGprOpIqTree HumaDutGprOpIqPacket.
From Huma Require Import HumaDutCsrPathRowIssue HumaDutGprIqExclusive.
From Huma Require Import HumaDutNpcDeepBackActive HumaDutNpcNextExpect HumaDutWbRobClass
 HumaDutWbRobGroup HumaDutGprIqFire HumaDutWbRobExpected HumaDutWbRobCapture.
Module StqFastTypeQBHeldArrival.
Import GprIqCompare GprIqExclusive CsrPathRowDispatch ReadZero MatchExtract.
Lemma recover d st p : observed d st -> (p<7)%nat ->
 flag st (id (GprIqExclusive.valid p))=true ->
 exists m, RobEnqueue.active st m /\ StqWrite.flag_of st (GprIqRequest.fire m)=true /\ GprOpIqRoute.owns st m p /\
   p=Z.to_nat (GprIqRank.rank st m).
Proof.
 intros H P E.
 pose proof (checked _ _ (proj1 (forallb_forall _ _) cert _ (proj2 (in_seq 7 0 p) ltac:(lia)))) as W.
 destruct (NpcDeepBackActive.reduced d st _ _ 8 H W eq_refl (gate _ P) E) as (m&M&T).
 pose proof (proj1 (proj2 (validated _ _ M P))) as D.
 assert (L:located (Stq.pg (out m p)) (Stq.ix (out m p)) (Stq.id (out m p)) 1) by exact (width_of (GprIqRank.linkof (out m p)) 1 (term m p) D).
 rewrite (MatchExtract.full d st _ (Z.of_nat m) 1 _ H W ltac:(lia) ltac:(lia)
   ltac:(change (Z.of_nat m+1<=8);lia) (field p m M) (proj1 (PhysicalPc.get _ _ H _ _ _ _ L))) in T.
 apply Z.eqb_eq in T. change (StqWrite.flag_of st (out m p)=true) in T.
 rewrite (GprIqSelect.enabled _ _ H _ _ M P),
  (GprIqRequest.active _ _ H _ M),!andb_true_iff,Z.eqb_eq in T.
 destruct T as [[S F] R].
 assert (A:RobEnqueue.active st m).
 { split;[exact M|]. unfold RobTally.take. rewrite S,(RobSend.ready _ _ H _ M S). reflexivity. }
 exists m. split;[exact A|]. split;[exact F|]. split.
 - exact (GprIqRequest.selected _ _ H _ _ A F P R).
 - rewrite R,Nat2Z.id. reflexivity.
Qed.

Import MatchExtract GprIqLayout WbRobRetained CsrPathRowLaunch CsrPathRowHistory.
Import CsrPathRowIssue.
Theorem issued init env s k l :
 DutTrace.legal init env s k -> (0<k)%nat -> (l<6)%nat -> flag (fst(s k)) (emit l)=true ->
 exists t m, route s t m k l /\ StqWrite.flag_of (fst(s(S t))) (GprIqRequest.fire m)=true /\
  RobEnqueue.active (fst(s(S t))) m /\
  tag (fst(s k)) l=RobDispatch.index (fst(s(S t))) m /\
  (forall q,(S t<=q<k)%nat -> running env s q).
Proof.
 intros L K J E.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (CsrPathRowLaunch.selected _ _ _ H J E) as (i&I&A).
 pose proof (CsrPathRowRead.current _ _ _ _ H J I A) as Y.
 destruct (history _ _ _ _ _ L K I Y) as (t&B&F&R).
 pose proof (proj1 B) as T.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [e U].
 destruct (CsrPathRowDispatch.allocation _ _ _ U I F) as (p&P&W&V).
 destruct (recover _ _ _ U P V) as (m&M&F0&O&G).
 assert (D:GprIqGrant.route s t m k (arg l)).
 { exists i,p,l. exact (conj B (conj J (conj eq_refl (conj O (conj W A))))). }
 exists t,m. split.
 - exists i. split;[exact (conj B (conj F A))|]. unfold GprIqDispatch.placed. now rewrite <- G.
 - split;[exact F0|]. split;[exact M|]. split;[|exact R].
   destruct (CsrPathIq.traced _ _ _ _ _ _ _ L (fun q Q=>proj2 (proj2 (R q Q)))
      (GprIqGrant.select _ _ _ _ _ _ _ L D)) as (z&Own&C).
   pose proof (proj1 M) as X. rewrite (GprOpIqRoute.forwarded _ _ U _ _ X Own) in C.
   specialize (C CsrPathIqFf.Rob). cbn [CsrPathIqFf.start CsrPathIqFf.width] in C.
   rewrite GprOpIqPacket.low in C by lia.
   destruct (CsrPathDispatch.certify _ X) as (_&_&_&_&_&_&_&_&Pin&_).
   rewrite (extract _ _ 19 7 _ _ (GprOpIqTree.well_bus _ X) ltac:(lia) ltac:(lia)
    ltac:(rewrite (proj1 (GprOpIqTree.wires _ X));lia) Pin) in C.
   unfold cut in C. rewrite StqWrite.cut_zero in C by lia. exact C.
Qed.

Import NpcNextExpect WbRobGroup.
Section Frame.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma activated r q g : certified r q g -> flag st (id (fire g))=true -> B (id (lsb q)) true.
Proof.
  intros (E4 & E5 & E6 & T1 & T2 & N18 & T3 & E19 & S & Fit & Neg & Int & F & L & Z & Sel & LD & O & Q & D) V.
  pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ Sel)) as J. rewrite V in J.
  pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ O J (tap_bit _ _ H _ _ _ LD)) as P.
  assert (First:B (id (first g)) true).
  { apply (compute _ _ H _ _ _ _ _ _ Q).
    unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr].
    change (B (id (with_load g)) true) in P. unfold PhysicalGuard.read in P. rewrite P. reflexivity. }
  apply (compute _ _ H _ _ _ _ _ _ D).
  unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr].
  unfold PhysicalGuard.read in First. rewrite First. reflexivity.
Qed.
End Frame.

Lemma pending init env s t m n : DutTrace.legal init env s (S(S t)) -> (n<128)%nat ->
  WbRobEnqueue.targets (fst(s(S t))) n m ->
  flag (fst(s(S t))) PhysicalGuard.running=true ->
  StqWrite.flag_of (fst(s(S t))) (GprIqRequest.fire m)=true ->
  Z.testbit (RobIndex.phy_pending (fst(s(S(S t)))) n) 0=true.
Proof.
 intros L N I R Y.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 pose proof (WbRobCapture.outcome _ _ _ _ _ _ L (WbRobEdge.physical _ N)) as Q.
 cbv zeta in Q. destruct (WbRobEnqueue.selected _ _ _ _ H N I) as [F C].
 unfold WbRobEdge.replaced in F. rewrite R,F,(WbRobExpected.mux _ _ _ H N),C in Q. rewrite Q.
 destruct (GprIqFire.grouped m (proj1 (proj1 I))) as (q&g&W&T&G).
 apply (WbRobClass.mask _ _ _ _ H W).
 apply (activated _ _ H _ _ _ T). rewrite G. exact Y.
Qed.
End StqFastTypeQBHeldArrival.
