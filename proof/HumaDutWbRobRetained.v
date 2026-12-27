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
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutWbRob HumaDutWbRobEdge HumaDutRobDoneIndex
 HumaDutRobDonePhysical HumaDutRobDonePort HumaDutRobDoneCursor HumaDutRobDoneBase HumaDutPriority
 HumaDutSqNextFields HumaDutSqNextEntries.
Module WbRobRetained.
Import WbRob WbRobEdge.
Definition unallocated (snapshots : nat -> IFF) j k n :=
  forall m, (j<=m<k)%nat -> replaced (fst (snapshots m)) n = false.
Lemma prefix start env snapshots k j :
  DutTrace.legal start env snapshots k -> (j<=k)%nat -> DutTrace.legal start env snapshots j.
Proof.
  intros (m & ins & outs & rows & M & I & O & R & A & B & L) J.
  exists m,ins,outs,rows. refine (conj M (conj I (conj O (conj R (conj A (conj B _)))))).
  intros i T. apply L;lia.
Qed.
Lemma preserve start env snapshots j k n :
  DutTrace.legal start env snapshots k -> (j<=k)%nat -> (n<128)%nat ->
  unallocated snapshots j k n -> ready (fst (snapshots j)) n ->
  forall p, (j<=p<=k)%nat -> ready (fst (snapshots p)) n.
Proof.
  intros L J N U Q p. induction p as [|p IH]; intros [A B].
  - assert (j=O) by lia. now subst.
  - destruct (Nat.eq_dec j (S p)) as [->|D]; [exact Q|].
    apply (stable start env snapshots p _ (prefix _ _ _ k (S p) L B) N (U p ltac:(lia))).
    apply IH. lia.
Qed.
Definition recorded_tag st n := word st (SqNextEntries.start (n mod 8) (n/8)+4).
Lemma slot_tag d st i :
  observed d st -> RobCursor.valid st -> (i<8)%nat ->
  Prf.preg st i = recorded_tag st (RobPhysical.index st i).
Proof.
  intros H V I. unfold Prf.preg. rewrite (RobPhysical.read d st i H V I).
  set (n:=RobPhysical.index st i).
  assert (A:(n mod 8 < 8)%nat) by (apply Nat.mod_upper_bound;lia).
  assert (B:(n/8 < 16)%nat).
  { apply Nat.div_lt_upper_bound;[lia|].
    unfold n,RobPhysical.index. exact (proj1 (RobPort.coordinates _ _ V I)). }
  exact (SqNextFields.read d st H (n mod 8) (n/8) 95 (SqNextEntries.start (n mod 8) (n/8)+4) 7 A B eq_refl).
Qed.
Theorem on_trace start env snapshots j k i w l r a :
  DutTrace.legal start env snapshots (S k) -> (j<k)%nat ->
  Priority.event (env k) (env (S k)) (fst (snapshots k)) i ->
  In (w,(l,r)) mapping ->
  let st := fst (snapshots j) in let after := fst (snapshots (S j)) in
  let n := Z.to_nat (rob_idx st w) in let retire := fst (snapshots k) in
  Arb.hit after a (fst l) = true ->
  unallocated snapshots j k n -> RobPhysical.index retire i = n ->
  regtag st w = a /\ word after (id (Arb.payload (fst l))) = ArbInteger.result st r /\
  (forall p, (j<p<=k)%nat -> ready (fst (snapshots p)) n) /\
  Z.testbit (Done.pending retire i) 0 = false /\ Prf.preg retire i = recorded_tag retire n.
Proof.
  intros L J E M st after n retire Hit U D.
  destruct (WbRobEdge.on_trace _ _ _ _ _ _ _ _ (prefix _ _ _ _ (S j) L ltac:(lia)) M Hit)
      as (T & V & N & Y).
  pose proof (DutEdge.previous _ _ _ _ L) as K.
  assert (P:forall p, (j<p<=k)%nat -> ready (fst (snapshots p)) n).
  { refine (preserve start env snapshots (S j) k n K J N _ (Y (U j ltac:(lia)))).
    intros p A. apply U. lia. }
  destruct (RobPhysical.event _ _ _ _ _ L E) as (I & C & _).
  destruct (Frame.at_edge _ _ _ _ K) as [d H].
  refine (conj T (conj V (conj P _))). rewrite (RobPhysical.pending d retire _ H C I),
    (slot_tag d retire _ H C I),D. exact (conj (P k ltac:(lia)) eq_refl).
Qed.
End WbRobRetained.
