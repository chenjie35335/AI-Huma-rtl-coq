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
From Huma Require Import HumaDutDest.
Import Dest.
Module DestTrace.
Lemma verified i : (i<8)%nat -> cert i.
Proof.
  do 8 (destruct i; [intros;vm_compute;repeat constructor;discriminate|]). lia.
Qed.
Lemma table st i : (i < 8)%nat ->
  prior st i rd_addr rd_addr_in = word st (key (data i)) /\
  prior st i wen wen_in = word st (key (en i)).
Proof. do 8 (destruct i;[intros;split;reflexivity|]). lia. Qed.
Theorem on_trace start env snapshots j i :
  DutTrace.legal start env snapshots j -> DutTrace.signal (env j) reset_n_id 1 1 ->
  (i<8)%nat -> let st := fst (snapshots j) in
  prior st i rd_addr rd_addr_in = dest st i mod 32 /\
  prior st i wen wen_in = Z.b2z (write st i).
Proof.
  intros L [_ M] I st.
  destruct (DutInput.at_edge _ _ _ _ L) as [d [H [A _]]].
  destruct (decoded d st H i (verified i I) (eq_trans (A _ _ _ Retire.reset_row) M)) as [D E].
  destruct (table st i I) as [X Y]. rewrite X,Y,D,E. split;[|reflexivity].
  unfold dest. rewrite !bitSlice_alt by lia. unfold bitSlice'.
  change ((word st (row i)/2^108) mod 32 = ((word st (row i)/2^108) mod 64) mod 32).
  generalize (word st (row i)/2^108). intro x.
  pose proof (Z.div_mod x 64 ltac:(lia)) as T.
  rewrite T at 1. replace (64*(x/64) + x mod 64) with (x mod 64 + (2*(x/64))*32) by ring.
  now rewrite Z.mod_add by lia.
Qed.
End DestTrace.
Print Assumptions DestTrace.on_trace.
