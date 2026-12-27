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
From Huma Require Import HumaDutStqPack HumaDutLoadCore.
Import StqPack.
From Huma Require Import HumaDutMatchFtqLogic HumaDutMatchFtqEdge.
Import LoadLogic MatchFtqBus.
From Huma Require Import HumaDutArbBus HumaDutStqWrite.
Import ArbBus.
From Huma Require Import HumaDutPclenFifoData.
Import PclenFifoData.
From Huma Require Import HumaDutPclenFifoRead HumaDutPclenFifoMask.
Import PclenFifoRead PclenFifoMask.
From Huma Require Import HumaDutStq HumaDutNpc HumaDutPclenRead HumaDutPclenFifoBus HumaDutPclenFront HumaDutPclenHold HumaDutMatchFtqRead HumaDutMatchReplay.
Import PclenFifoBus MatchReplay.

From Huma Require Import HumaDutPclenFifoEdge HumaDutMatchFront HumaDutMatchF2B HumaDutMatchF2BEdge
 HumaDutMatchF2BRead HumaDutMatchF2BMask HumaDutMatchHold HumaDutMatchSource HumaDutNpcDeepJalWriteBus
 HumaDutNpcDeepJalWriteHistory HumaDutNpcDeepJalWritePc.

Module NpcDeepJalFifoBits.
Import MatchFront.
Definition corrected l := Tap (277467-3*l) 1 None 318 (Z.to_nat (858-l)).
Definition next_pc:=Tap 277363 32 None 359 174.
Definition fetch_pc:=Tap 172939 846 (Some 40) 310 114.
Definition layout a w t:=forall q,0<=q<8 -> field data (a+ofs q) w=Some t.
Lemma targets : layout 1119 32 (Some next_pc).
Proof.
 intros q Q. replace q with (Z.of_nat (Z.to_nat q)) by lia. remember (Z.to_nat q) as n.
 do 8 (destruct n;[vm_compute;reflexivity|]);lia.
Qed.
Lemma directions l : 0<=l<8 -> layout (281+l) 1 (Some (corrected l)).
Proof.
 intros L q Q. replace q with (Z.of_nat (Z.to_nat q)) by lia.
 replace l with (Z.of_nat (Z.to_nat l)) by lia. remember (Z.to_nat q) as n. remember (Z.to_nat l) as i.
 do 8 (destruct n;[do 8 (destruct i;[vm_compute;reflexivity|]);lia|]);lia.
Qed.
Lemma addresses : layout 313 806 (Some fetch_pc).
Proof.
 intros q Q. replace q with (Z.of_nat (Z.to_nat q)) by lia. remember (Z.to_nat q) as n.
 do 8 (destruct n;[vm_compute;reflexivity|]);lia.
Qed.
Lemma splitword : layout 256 9 None.
Proof.
 intros q Q. replace q with (Z.of_nat (Z.to_nat q)) by lia. remember (Z.to_nat q) as n.
 do 8 (destruct n;[vm_compute;reflexivity|]);lia.
Qed.
End NpcDeepJalFifoBits.
