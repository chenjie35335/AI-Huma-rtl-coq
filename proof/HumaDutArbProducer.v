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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbHistory HumaDutGprData
  HumaDutGprAddr HumaDutUValue HumaDutFetchLine HumaDutCapture HumaDutCapture0
  HumaDutPriority HumaDutCsrEvent.
Import ArbIssue.
Module ArbProducer.
Local Opaque lanes.
Definition eligible st a l := In l lanes /\ match_tag st a l = true.
Definition quiet st a := forall l, In l lanes -> match_tag st a l = false.
Definition agreeing st a y :=
  (exists l, eligible st a l) /\
  forall l, eligible st a l -> data st l = y.
Lemma silent st a : issue st a = None <-> quiet st a.
Proof.
  unfold issue,union,replies,quiet.
  assert (E:filter (match_tag st a) lanes = [] <->
    forall l, In l lanes -> match_tag st a l = false).
  { split.
    - intros F l L. destruct (match_tag st a l) eqn:M;[|reflexivity].
      assert (I:In l (filter (match_tag st a) lanes)) by (apply filter_In;auto).
      rewrite F in I. contradiction.
    - intro F. destruct (filter (match_tag st a) lanes) as [|l ls] eqn:T;[reflexivity|].
      assert (I:In l (filter (match_tag st a) lanes)) by (rewrite T;now left).
      apply filter_In in I as [L M]. rewrite (F l L) in M. discriminate. }
  rewrite <- E. destruct (filter _ _);[split;reflexivity|split;discriminate].
Qed.
Lemma flush st a :
  flag st PhysicalGuard.running = false \/ flag st 89879 = true ->
  quiet st a.
Proof.
  intros F l _. unfold match_tag,ArbKill.keep.
  destruct F as [->| ->];[reflexivity|now rewrite andb_false_r].
Qed.
Lemma same_value xs y : xs <> [] -> (forall x, In x xs -> x = y) ->
  union xs = Some y.
Proof.
  induction xs as [|x xs IH];[contradiction|]. intros _ S.
  assert (X:x=y) by (apply S;now left). subst x.
  destruct xs as [|z zs].
  - cbn [union fold_right]. now rewrite Z.lor_0_r.
  - specialize (IH ltac:(discriminate) (fun x I => S x (or_intror I))).
    change (Some (fold_right Z.lor 0 (z::zs)) = Some y) in IH.
    injection IH as V.
    change (Some (Z.lor y (fold_right Z.lor 0 (z::zs))) = Some y).
    cbn [fold_right]. now rewrite V,Z.lor_diag.
Qed.
Lemma produced st a y : agreeing st a y -> issue st a = Some y.
Proof.
  intros [[l [L T]] A]. apply same_value.
  - assert (I:In (data st l) (replies st a lanes)).
    { unfold replies. apply in_map. apply filter_In. auto. }
    intro E. rewrite E in I. contradiction.
  - intros x X. unfold replies in X. apply in_map_iff in X as [r [<- R]].
    apply A. now apply filter_In.
Qed.

Definition carries (snapshots:nat->IFF) k a y :=
  let st := fst (snapshots k) in let next := fst (snapshots (S k)) in
  if flag next PhysicalGuard.running then agreeing st a y else y = 0.
Definition preserves (snapshots:nat->IFF) k a y :=
  let st := fst (snapshots k) in let next := fst (snapshots (S k)) in
  if flag next PhysicalGuard.running then quiet st a \/ agreeing st a y else y = 0.
Definition witness (snapshots:nat->IFF) j a y :=
  exists b, (b<=j)%nat /\
    (match b with O => y = 0 | S k => carries snapshots k a y end) /\
    forall k, (b<=k<j)%nat -> preserves snapshots k a y.
Lemma write snapshots k a y : carries snapshots k a y ->
  ArbHistory.event snapshots a (S k) = Some y.
Proof.
  unfold carries. cbn [ArbHistory.event].
  destruct (flag _ _);[apply produced|intros ->;reflexivity].
Qed.
Lemma hold snapshots k a y : preserves snapshots k a y ->
  ArbHistory.event snapshots a (S k) = None \/ ArbHistory.event snapshots a (S k) = Some y.
Proof.
  unfold preserves. cbn [ArbHistory.event].
  destruct (flag _ _);[|intros ->;now right].
  intros [Q|P];[left;now apply silent|right;now apply produced].
Qed.
Lemma latest snapshots j a y : witness snapshots j a y -> ArbHistory.last snapshots a j y.
Proof.
  intros (b & B & W & Q). induction j as [|j IH].
  - assert (b=O) as -> by lia. exists O. split;[lia|]. split;[rewrite W;reflexivity|intros;lia].
  - apply ArbHistory.last_succ. destruct (Nat.eq_dec b (S j)) as [->|N].
    + left. now apply write.
    + destruct (hold _ _ _ _ (Q j ltac:(lia))) as [F|F];[|now left].
      right. split;[exact F|]. apply IH;[lia|intros k K;apply Q;lia].
Qed.
Definition delivers (snapshots:nat->IFF) j i y :=
  let a := Prf.preg (fst (snapshots j)) i in
  if a =? 0 then y = 0 else witness snapshots j a y.
Lemma discharge snapshots j i y : delivers snapshots j i y ->
  ArbHistory.produces snapshots j i y.
Proof.
  unfold delivers,ArbHistory.produces. destruct (Prf.preg _ _ =? 0);[now symmetry|apply latest].
Qed.
Theorem on_trace start env snapshots j n :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in let x := FetchLine.instruction prev i in
  (69<=n<=70)%nat ->
  (Priority.event (env j) (env (S j)) prev i ->
   GprAddr.rd st x <> 0 -> forall y,
   UValue.write st x (Capture.prior prev i pc pc_in) = Some y ->
   delivers snapshots j i y) ->
  PhysicalEvent.passes st n.
Proof.
  intros L st prev i x N K. refine (GprData.on_trace _ _ _ _ n L N _).
  intros E R y Y. apply discharge. exact (K E R y Y).
Qed.

End ArbProducer.
