From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutLoadFetch HumaDutEdgeRetire.
From Huma Require Import HumaDutLoadCore HumaDutFetchLine HumaDutRobFlags HumaDutMemoryValid
  HumaDutCsrIrq HumaDutWalkBank2 HumaDutPriority HumaDutPc.
From Huma Require Import HumaDutFetchValid HumaDutWalkBank0 HumaDutWalkBank1.
From Huma Require Import HumaDutReadRoute HumaDutReadTree HumaDutArbBus.
Import LoadLogic.
From Huma Require Import HumaDutWalkNextBare HumaDutWalkNextBareIdle HumaDutStqWrite
  HumaDutPrfEdge HumaDutWalkNextBareMissMux HumaDutWalkNextBareMissStep HumaDutWalkNextBareMissTrace.
Import ArbBus StqWrite WalkMissMux.
From Huma Require Import HumaDutWalkNextBareLive HumaDutWalkNextBareTrace HumaDutWalkNextMode
  HumaDutWalkPorts HumaDutRetirement.
Module WalkReply.
Section Trace.
Variables (start:State) (env:nat->State) (snapshots:nat->State*State) (j:nat).
Let at_t t := fst (snapshots t).
Definition packet i :=
  exists t, (0<t<=j)%nat /\ flag (at_t t) 159120=true /\
    WalkLive.last_bypass snapshots t /\ WalkOrigin.carry (at_t t) (at_t j) i.
Hypothesis L:DutTrace.legal start env snapshots (S j).
Let old := at_t j.
Let st := at_t (S j).
Let i := Slots.slot (env (S j)).
Lemma path : packet i -> WalkMiss.packet env snapshots j i.
Proof.
  intros (t & [P N] & A & B & C). exists t.
  exact (conj N (conj (WalkLive.reply _ _ _ _ (WalkOrigin.prefix _ _ _ _ t L ltac:(lia)) P A B) C)).
Qed.
Lemma records : (pick old 1 WalkBare.satp =? 1) = false ->
  WalkOrigin.aligned old i -> packet i -> WalkMode.records old st i.
Proof.
  intros M A P. exact (WalkMiss.records env snapshots start j L M A (path P)).
Qed.
Theorem on_event :
  Priority.event (env j) (env (S j)) old i -> CsrIrq.arbitration old st ->
  (pick old 1 WalkBare.satp =? 1) = false ->
  (CsrIrq.taken old = false -> WalkOrigin.aligned old i /\ packet i) ->
  forall n, (2<=n<=11)%nat -> WalkPorts.passes st n.
Proof.
  intros E C M O. apply (WalkMode.on_event _ _ _ _ L E C).
  intro T. exact (records M (proj1 (O T)) (proj2 (O T))).
Qed.
End Trace.
End WalkReply.
