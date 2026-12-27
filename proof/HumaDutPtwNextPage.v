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
From Huma Require Import HumaDutWalkNext.
Import WalkNext.
From Huma Require Import HumaDutWalkNextGate HumaDutWalkNextRef HumaDutWalkNextMode
  HumaDutPtwNextInputs HumaDutPtwNextGate HumaDutPtwNextEdge HumaDutPtwNextObserved
  HumaDutPtwNextAligned HumaDutPtwNextTags HumaDutPtwNextKeep HumaDutPtwNextValid.
From Huma Require HumaWalkChecker.
Import WalkGate WalkRef WalkNext LoadLogic PtwInputs PtwEdge PtwObserved PtwAligned PtwTags PtwKeep.
From Huma Require Import HumaDutReadZero HumaDutReadRoute HumaDutArbBus HumaDutPtwNextQuery.
From Huma Require Import HumaDutPtwNextPhysical HumaDutPtwNextRecords
  HumaDutWalkNextPa HumaDutWalkNextBareTrace HumaDutWalkNextBareFtq
  HumaDutCapture0 HumaDutSlotsBank0 HumaDutWalkPorts HumaDutRetirement.
Module PtwPage.
Import PtwQuery.
Lemma low x v w n : 0<=n -> parts x (bitSlice v 0 n) w n = parts x v w n.
Proof.
  intro N. unfold parts. rewrite bitSlice_alt by lia. unfold bitSlice'.
  rewrite Z.sub_0_r,Z.pow_0_r,Z.div_1_r,Z.mod_mod by (apply Z.pow_nonzero;lia). reflexivity.
Qed.
Lemma big x v a : 0<=x<2^10 -> v/64=a/64 ->
  parts (parts x (bitSlice a 12 22) 10 10) v 20 12 = parts x (bitSlice v 0 22) 10 22.
Proof.
  intros X D. assert (A:0<=bitSlice a 12 22<2^10) by exact (bitSlice_bounds 12 22 _).
  assert (B:0<=bitSlice v 0 12<2^12) by exact (bitSlice_bounds 0 12 _).
  assert (C:0<=bitSlice v 0 22<2^22) by exact (bitSlice_bounds 0 22 _).
  rewrite (parts_add _ _ 10 10 ltac:(lia) ltac:(lia) X A),<- (low _ v 20 12 ltac:(lia)).
  rewrite (parts_add (x*2^10+bitSlice a 12 22) _ 20 12 ltac:(lia) ltac:(lia) ltac:(lia) B),
          (parts_add _ _ 10 22 ltac:(lia) ltac:(lia) X C).
  assert (Q:a/2^12=v/2^12).
  { change (a/(64*64)=v/(64*64)). rewrite <- !Z.div_div,D by lia. reflexivity. }
  rewrite !bitSlice_alt by lia. unfold bitSlice'. rewrite Q,Z.pow_0_r,!Z.div_1_r.
  change ((x*1024+v/4096 mod 1024)*4096+v mod 4096=x*4194304+v mod 4194304).
  pose proof (Z.div_mod v 4096 ltac:(lia)).
  pose proof (Z.div_mod (v/4096) 1024 ltac:(lia)).
  pose proof (Z.div_mod v 4194304 ltac:(lia)).
  assert (K:v/4096/1024=v/4194304) by (rewrite Z.div_div by lia;reflexivity). lia.
Qed.
Definition translate r l a :=
  if HumaWalkChecker.dut_descend r then bitSlice l 10 30
  else parts (bitSlice r 20 30) (bitSlice a 12 22) 10 10.
Definition expected old i :=
  translate (bitSlice (fetch old i) 32 64) (bitSlice (fetch old i) 0 32) (WalkPa.base old i).
Definition page old i := bitSlice (fetch old i) 395 415.
Definition match_page old st i :=
  FetchValid.fault old i=false ->
  page old i = if enabled_i st then expected old i else bitSlice (WalkPa.base old i) 12 32.
Section Run.
Variables (start:State) (env:nat->State) (snapshots:nat->State*State) (j:nat).
Hypothesis L:DutTrace.legal start env snapshots (S j).
Let st:=fst (snapshots (S j)).
Let old:=fst (snapshots j).
Let i:=Slots.slot (env (S j)).
Lemma pcmatch : WalkOrigin.aligned old i -> word st 104617 = WalkPa.va old i.
Proof.
  intros [PC G]. pose proof (proj2 (Priority.capture _ _ _ _ L pc pc_in pc_checked pc_ff)) as [R K].
  change (sfind 104617 st = Sret (HMapBits (Build_SZ (prior old i pc pc_in) 32 false))) in K.
  unfold word. rewrite K. exact (eq_sym PC).
Qed.
Lemma formula : WalkOrigin.aligned old i -> WalkGate.ok st=true ->
  fetch_pa st = parts (if enabled_i st then expected old i else bitSlice (WalkPa.base old i) 12 32)
                     (WalkPa.va old i) 20 12.
Proof.
  intros A O. pose proof (pcmatch A) as P. destruct A as [_ G].
  unfold fetch_pa. destruct (enabled_i st) eqn:I.
  - destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
    pose proof (PtwInputs.selected _ _ _ _ true L) as R.
    change (word st 104445 = bitSlice (fetch old i) 32 64) in R.
    pose proof (PtwPhysical.selected _ _ _ _ L) as F.
    change (word st 104515 = bitSlice (fetch old i) 0 32) in F.
    rewrite (PtwPhysical.translated d st H I O).
    change ((if HumaWalkChecker.dut_descend (word st 104445)
       then parts (bitSlice (word st 104515) 10 30) (bitSlice (word st 104617) 0 12) 20 12
       else parts (bitSlice (word st 104445) 20 30) (bitSlice (word st 104617) 0 22) 10 22)
       = parts (expected old i) (WalkPa.va old i) 20 12).
    unfold expected,translate. rewrite R,F,P. destruct (HumaWalkChecker.dut_descend _).
    + apply low. lia.
    + symmetry. apply big;[exact (bitSlice_bounds 20 30 _)|exact G].
  - rewrite P. symmetry. apply WalkOrigin.merge;[unfold WalkPa.va;apply Z.mod_pos_bound;lia|exact G].
Qed.
Theorem result :
  Priority.event (env j) (env (S j)) old i -> WalkFtq.guards old i ->
  negb (FetchValid.fault old i) = WalkGate.ok st -> match_page old st i ->
  PtwRecords.fetch_result old st i.
Proof.
  intros E U F M. split;[exact F|]. intro O.
  rewrite (formula (WalkFtq.aligned _ _ _ _ L E U) O).
  unfold WalkPa.physical. fold (page old i).
  rewrite <- F in O. rewrite (M (proj1 (negb_true_iff _) O)). reflexivity.
Qed.
End Run.
End PtwPage.
