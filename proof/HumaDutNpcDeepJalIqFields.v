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
From Huma Require Import HumaDutNpcDeepJalIqGroup. Import NpcDeepJalIqGroup.
Module NpcDeepJalIqFields.
Definition cls l:= Tap (nth (Z.to_nat l) [329611;329606;329600;329595;329589;329582;329576;329570] 0) 2 None 513 (Z.to_nat (125+2*l)).
Definition target l:= Tap (nth (Z.to_nat l) [160260;160273;160286;160301;160317;160333;160350;160366] 0) 32 None 517 (Z.to_nat (151+l)).
Definition inst l:=Tap (nth (Z.to_nat l) [160139;160150;160160;160173;160184;160194;160205;160217] 0) 32 None 504 (Z.to_nat (357+l)).
Lemma fields l: 0<=l<8 ->
 field group (272+2*l) 2=Some (Some (cls l)) /\
 field group (288+32*l) 32=Some (Some (target l)) /\
 field group (32*l) 32=Some (Some (inst l)).
Proof.
 intro X. assert (K:l=Z.of_nat (Z.to_nat l)) by lia.
 rewrite K. remember (Z.to_nat l) as i. do 8 (destruct i;[vm_compute;repeat split|]);lia.
Qed.
End NpcDeepJalIqFields.
