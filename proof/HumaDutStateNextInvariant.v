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
From Huma Require Import HumaDutStateNextTimeline HumaDutStateNextVisible
 HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutWbRobOrigin HumaDutWbRobRetained
 HumaDutRobDonePhysical HumaDutRobDoneCursor HumaDutRobDonePort HumaDutMatchDispatch.
From Huma Require Import HumaDutStateNextOwner HumaDutStateNextProducer HumaDutWbRobEdge
  HumaDutWbRobAlloc HumaDutWbRobTagTrace HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutStateNextAge.
Module StateNextInvariant.
Import StateNextTimeline StateNextCondition StateNextStep StateNextOwner WbRobRetained StateNextAge.
Lemma held env snapshots r m k p :
  quiet env snapshots r m k -> (m<=p<=k)%nat ->
  last_tag env snapshots r k = last_tag env snapshots r p.
Proof.
  induction k as [|k IH];intros Q B.
  - assert (p=O) by lia. now subst.
  - destruct (Nat.eq_dec p (S k));[now subst|].
    unfold last_tag at 1. cbn [newest latest]. rewrite (Q (S k) ltac:(lia)).
    apply IH;[intros j J;apply Q;lia|lia].
Qed.

(* Each obligation refers to a physical writeback packet, rather than
   equality of an architectural state or an adapter assertion. The
   allocation edge t+1 publishes its ROB entry at t+2. *)
Record discipline (env:nat->State) (s:nat->IFF) (k:nat) : Prop := {
  packet_tag : forall n a z, StateNextProducer.issued (fst (s k)) n a z -> a<>0 ->
    recorded_tag (fst (s k)) n = a;
  fresh : forall n a z t r, StateNextProducer.issued (fst (s k)) n a z -> a<>0 ->
    owner s k n a t -> 0<r<32 -> last_tag env s r (S t) <> a;
  single_owner : forall n a z t m r n' t',
    StateNextProducer.issued (fst (s k)) n a z -> a<>0 ->
    (m<=k)%nat -> owner s k n a t -> owner s m n a t ->
    owner s m n' a t' -> retired s m r a n' -> n=n';
  completed : forall n a z t m,
    StateNextProducer.issued (fst (s k)) n a z -> a<>0 ->
    (m<=k)%nat -> owner s k n a t -> owner s m n a t ->
    RobIndex.phy_pending (fst (s m)) n = 0 ->
    (forall p, (m<=p<=k)%nat -> WbRobEdge.ready (fst (s p)) n) ->
    z=ArbReplay.replay s a k
}.
Lemma safe env s k : discipline env s k -> ~ collision env s k.
Proof.
  intros [Tag Fresh Unique Done] (r & n & z & B & _ & A & Send & D & Risk & _).
  destruct Risk as [Bad|m t _ _ Q T O|m t T Q Ret Old O Zero Ready|
                    m q t u T Q Ret Diff Old Then O|m q t u T Q Ret Old O].
  - exact (Bad (Tag _ _ _ Send A)).
  - apply (Fresh _ _ _ _ _ Send A O B). symmetry. apply (held _ _ _ _ _ _ Q). lia.
  - exact (D (Done _ _ _ _ _ Send A T O Old Zero Ready)).
  - exact (Diff (Unique _ _ _ _ _ _ _ _ Send A T O Then Old Ret)).
  - apply (Fresh _ _ _ _ _ Send A O B). symmetry. apply (held _ _ _ _ _ _ Q). lia.
Qed.

Theorem on_trace start env snapshots j :
  DutTrace.legal start env snapshots j ->
  (forall t, S (S (S t)) = j ->
      DutTrace.signal (env j) reset_n_id 1 1 ->
      DutTrace.signal (env (S (S t))) reset_n_id 1 1 ->
      DutTrace.signal (env (S t)) reset_n_id 1 1 ->
      flag (fst (snapshots (S t))) 89879 = false ->
      discipline env snapshots (S t)) ->
  DutTrace.guarded (fst (snapshots j)) (nth 112 assert_ports (0,0)).
Proof.
  intros L H. apply (proj2 (StateNextAge.on_trace _ _ _ _ L)).
  intros R t E U V G. exact (safe _ _ _ (H t E R U V G)).
Qed.
End StateNextInvariant.
