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
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutLdEnable HumaDutPriority.
Import LdEnable.
Module LdTrace.
Lemma verified i : (i < 8)%nat -> cert i.
Proof.
  do 8 (destruct i; [intros; vm_compute; repeat constructor; discriminate|]). lia.
Qed.
(* Selected LDQ response record indexed by the retiring ROB number.
   {seen, wrap, virtual address, physical address, aligned data, width}. *)
Definition report st i := word st (nth i [177054;177066;177078;177088;177100;177111;177122;177134] 0).
Lemma table st i : (i < 8)%nat ->
  prior st i ld_en ld_en_in = word st (key (enable i)) /\
  prior st i ld_addr ld_addr_in = bitSlice (report st i) 38 70 /\
  prior st i ld_width ld_width_in = bitSlice (report st i) 0 6 /\
  prior st i ld_data ld_data_in = bitSlice (report st i) 6 38.
Proof. do 8 (destruct i; [intros;repeat split;reflexivity|]). lia. Qed.
Theorem on_trace start env snapshots j i :
  DutTrace.legal start env snapshots j -> (i < 8)%nat ->
  let prev := fst (snapshots j) in
  prior prev i ld_en ld_en_in = Z.b2z (valid prev i).
Proof.
  intros L I prev. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  rewrite (proj1 (table prev i I)). exact (decoded d prev H i (verified i I)).
Qed.
Theorem retired start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let prev := fst (snapshots j) in let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) prev i ->
  prior prev i ld_en ld_en_in = Z.b2z ((kind prev i =? 5) && negb (trap prev)).
Proof.
  intros L prev i [_ [_ E]].
  unfold prev,i. rewrite (on_trace _ _ _ _ _ (DutEdge.previous _ _ _ _ L) (proj1 (Slots.on_trace _ _ _ _ L))).
  unfold valid. fold prev i. rewrite E. reflexivity.
Qed.
End LdTrace.
Print Assumptions LdTrace.retired.
