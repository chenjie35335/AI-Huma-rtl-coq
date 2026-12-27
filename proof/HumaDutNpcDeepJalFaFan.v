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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWalkNextIqArray.
Import MatchFtqBus WalkIq.
From Huma Require Import HumaDutWalkNextIqMask HumaDutStqPack.
From Huma Require Import HumaDutWalkNextIqRead HumaDutArbBus HumaDutLoadCore HumaDutStqWrite HumaDutWalkNextIqFlat.
Import ArbBus LoadLogic.
Module NpcDeepJalFaFan.
Definition source st:=word st 168277.
Fixpoint bits n := match n with O=>32 | S m=>bits m + bits m end.
Fixpoint repeat_bus x n := match n with O=>x | S m=>parts (repeat_bus x m) (repeat_bus x m) (bits m) (bits m) end.
Fixpoint copies_of n := match n with O=>node 168277 | S m=>join (bits m+bits m) (bits m) (copies_of m) (copies_of m) end.
Lemma limit n:(n<=4)%nat -> 0<bits n<2^32.
Proof. intro N. do 5 (destruct n;[vm_compute;split;reflexivity|]);lia. Qed.
Lemma copies d st n : observed d st -> (n<=4)%nat ->
 good d st (bits n) (copies_of n) (repeat_bus (source st) n).
Proof.
 intros H. induction n as [|n IH];intro B.
 - exact (PhysicalPc.get _ _ H 168277 32 57 328 ltac:(vm_compute;auto)).
 - specialize (IH ltac:(lia)). pose proof (limit n ltac:(lia)) as P.
   split;[exact (ArbBus.range _ _ _ _ (proj1 P) (proj1 P))|].
   exact (join_value _ _ _ _ _ _ _ _ (proj1 P) P (proj2 IH) (proj2 IH)).
Qed.
End NpcDeepJalFaFan.
