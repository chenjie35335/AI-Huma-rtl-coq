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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank0
  HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutEdgeRetire HumaDutCapture HumaDutCapture0 HumaDutCapture1 HumaDutCapture2
  HumaDutCapture3 HumaDutWb HumaDutWbSelect HumaDutStoreTrace HumaDutPc
  HumaDutCsrTrace HumaDutCsrEvent HumaStore LatestVisibleWrite.
From Huma Require Import HumaDutPriority HumaDutCommit HumaDutEdge HumaDutFrame
  HumaDutStoreDecode HumaDutStoreDecodeData HumaDutLoadAddress.
Import Bus Capture.
From Huma Require Import HumaDutStqTrace HumaDutStore HumaDutLoadCore.
Module StoreBus.
Definition contract prev st i :=
  let q := StqTrace.qid prev i in
  let w := StoreDecode.size st in
  StqTrace.active prev i = StoreDecode.enabled st /\
  (StoreDecode.enabled st = true ->
    StqTrace.pa prev q = LoadAddress.address st /\
    HumaStore.width (StqTrace.func prev q) = w /\
    StqTrace.operand prev q mod 2^w = StoreDecodeData.rs2 st mod 2^w).
Lemma mask st : spec_mask (StoreDecode.size st) = Z.ones (StoreDecode.size st).
Proof.
  unfold StoreDecode.size. destruct (LoadLogic.hit st 8227),(LoadLogic.hit st 4131);reflexivity.
Qed.
Lemma size_ok st : NativeStore.sizes (StoreDecode.size st).
Proof.
  unfold NativeStore.sizes, StoreDecode.size.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end;tauto.
Qed.
Lemma masked st x :
  x mod 2^(StoreDecode.size st) = StoreDecodeData.rs2 st mod 2^(StoreDecode.size st) ->
  Z.land (Z.lxor x (StoreDecodeData.candidate st)) (spec_mask (StoreDecode.size st)) = 0.
Proof.
  intro E. unfold StoreDecodeData.candidate.
  pose proof (proj1 (StoreDecode.width_range st)) as B.
  rewrite mask, (Z.land_ones (StoreDecodeData.rs2 st) _ B), <- E, <- (Z.land_ones x _ B) by lia.
  apply checker_masked_xor.
Qed.
Theorem step start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  PhysicalGuard.active st -> contract prev st i -> StoreTrace.outputs_ok st.
Proof.
  intros L st prev i A [W P].
  pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
  destruct (StqTrace.on_trace _ _ _ _ i (DutEdge.previous _ _ _ _ L) I) as (_ & B & C & D & E).
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (StoreDecode.trace _ _ _ _ L A) as [Y Z].
  pose proof (proj2 (Priority.capture _ _ _ _ L _ _ st_en_checked st_en_ff)) as En.
  pose proof (proj2 (Priority.capture _ _ _ _ L _ _ st_width_checked st_width_ff)) as Wid.
  pose proof (proj2 (Priority.capture _ _ _ _ L _ _ st_addr_checked st_addr_ff)) as Addr.
  pose proof (proj2 (Priority.capture _ _ _ _ L _ _ st_data_checked st_data_ff)) as Data.
  fold st prev i in En,Wid,Addr,Data,B,C,D,E,Y,Z.
  change (DutTrace.signal st 103987 1 (prior prev i st_en st_en_in)) in En.
  change (DutTrace.signal st 104019 6 (prior prev i st_width st_width_in)) in Wid.
  change (DutTrace.signal st 103992 32 (prior prev i st_addr st_addr_in)) in Addr.
  change (DutTrace.signal st 104048 32 (prior prev i st_data st_data_in)) in Data.
  rewrite B,W in En. rewrite C in Wid. rewrite D in Addr. rewrite E in Data.
  pose proof (StoreTrace.enabled _ _ H _ En Y) as V.
  assert (T : Frame.target d st 21 /\ Frame.target d st 22 /\ Frame.target d st 23).
  { destruct (StoreDecode.enabled st) eqn:F;[|exact (StoreTrace.no_payload _ _ H Y)].
    destruct (P eq_refl) as [PA [Size Val]]. destruct (Z eq_refl) as [R U].
    rewrite PA in Addr. rewrite Size in Wid.
    refine (StoreTrace.store_payload _ _ H _ _ _ _ _ (size_ok st) (masked _ _ Val)).
    exact (conj Addr (conj R (conj Wid (conj
      (ex_intro _ _ (conj U (Z.mod_small _ _ (StoreDecode.width_range st))))
      (conj Data (StoreDecodeData.trace _ _ _ _ L A F)))))). }
  destruct T as [T1 [T2 T3]]. intros n N. apply (Frame.pass _ _ H);
    destruct N as [<-|[<-|[<-|[<-|[]]]]];first [assumption|lia].
Qed.
End StoreBus.
Print Assumptions StoreBus.step.
