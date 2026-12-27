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
From Huma Require Import HumaDutNpcDeepJalIqRead HumaDutNpcDeepJalIqMask HumaDutNpcDeepJalIqGroup HumaDutNpcDeepJalIqFan.
From Huma Require Import HumaDutNpcDeepJalIqBus HumaDutMatchFtqEdge HumaDutStq HumaDutWalkNextIqStep HumaDutWalkNextIqOrigin.
Import NpcDeepJalIqBus NpcDeepJalIqMask NpcDeepJalIqGroup NpcDeepJalIqFan NpcDeepJalIqRead.
From Huma Require Import HumaDutNpcDeepJalIqTrace HumaDutNpcDeepJalIqFields
 HumaDutMatchFront HumaDutMatchFtqOrigin HumaDutFrontOrigin HumaDutFrontIq HumaDutIqOccupied HumaDutMatchSource HumaDutWbRobRetained.
Module NpcDeepJalIqOrigin.
Import MatchFront NpcDeepJalIqFields.
Theorem linked init env s u t l :
 DutTrace.legal init env s u -> WalkIqOrigin.source s u=Some t -> 0<=l<8 ->
 StqWrite.cut (word (cycle s u) 160399) (272+2*l) 2=word (cycle s t) (key (cls l)) /\
 StqWrite.cut (word (cycle s u) 160399) (288+32*l) 32=word (cycle s t) (key (target l)) /\
 StqWrite.cut (word (cycle s u) 160399) (32*l) 32=word (cycle s t) (key (inst l)).
Proof.
 intros L O B. pose proof (proj1 (WalkIqOrigin.decode _ _ _ _ _ L O)) as J.
 destruct (Stq.on_trace _ _ _ _ (WbRobRetained.prefix _ _ _ _ t L ltac:(lia))) as [d [H U]].
 destruct (fields _ B) as [C [A I]].
 assert (D:width NpcDeepJalIqGroup.group=617) by reflexivity.
 split;[|split];rewrite (NpcDeepJalIqTrace.recovered _ _ _ _ _ _ _ L O) by lia.
 - exact (ArbBus.slice d _ _ (272+2*l) 2 (Some (cls l)) H group_valid ltac:(lia) ltac:(lia) ltac:(rewrite D;lia) C).
 - exact (ArbBus.slice d _ _ (288+32*l) 32 (Some (target l)) H group_valid ltac:(lia) ltac:(lia) ltac:(rewrite D;lia) A).
 - exact (ArbBus.slice d _ _ (32*l) 32 (Some (inst l)) H group_valid ltac:(lia) ltac:(lia) ltac:(rewrite D;lia) I).
Qed.
End NpcDeepJalIqOrigin.
