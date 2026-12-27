From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic ReadZero.
From Huma Require Import HumaDutBus HumaDutGuard HumaDutTrace HumaDutEdge HumaDutWbBase.
Import Bus.
From Huma Require Import HumaDutCapture.

From Huma Require Import HumaDutNpcDeepLdIqBusyBits HumaDutRetire HumaDutInput
 HumaDutStqFastTypeQBWakeDemand.
Module NpcDeepLdIqBusyEdge.
Import NpcDeepLdIqBusyBits.
Lemma step init env s j i :
 DutTrace.legal init env s (S j) -> DutTrace.signal (env j) reset_n_id 1 1 ->
 0<i<128 -> let st:=fst(s j) in
 asleep (fst(s(S j))) i=(offered st i || (asleep st i && negb (freed st i))).
Proof.
 intros L [_ R] I st.
 destruct (DutEdge.at_edge _ _ _ _ L) as [m [M U]].
 pose proof (Capture.capture _ _ _ M U 128 (Tap 235498 128 None 848 857) (Tap 273753 128 None 570 623)
   ltac:(vm_compute;repeat split;try congruence)) as E.
 change (word (fst(s(S j))) 235498=word st 273753) in E.
 destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [W _]]].
 assert (Run : PhysicalGuard.read d st 2 true) by exact (eq_trans (W _ _ _ Retire.reset_row) R).
 assert (B:drives (ReadZero.L 273753 570 623) 128 (VExprCond (node 2) (node 7091) (RV.lit 128 0))) by (vm_compute;reflexivity).
 pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ 0 B ltac:(lia) Run
   (PhysicalPc.get _ _ H 7091 128 568 506 ltac:(vm_compute;auto)) ltac:(split;[lia|reflexivity])) as A.
 assert (Y:word st 273753=word st 7091).
 { unfold word at 1. pose proof (WbBase.observed_pin _ _ _ _ _ (proj2 A)) as T. change (sfind 273753 st=WbBase.bits 128 (word st 7091)) in T. rewrite T. reflexivity. }
 unfold asleep, StqFastTypeQBWakeDemand.asleep at 1. rewrite E,Y. exact (trace _ _ _ H I).
Qed.
End NpcDeepLdIqBusyEdge.
