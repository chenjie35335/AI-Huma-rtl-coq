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
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqView HumaDutMatchFtqLatch
  HumaDutMatchFtqLogic HumaDutMatchFtqMask HumaDutMatchFtqEdge HumaDutStqPack HumaDutLoadCore.
Import MatchFtq MatchFtqBus MatchFtqMask MatchFtqEdge.
From Huma Require Import HumaDutMatchDiagTrace HumaDutStq.
Import StqPack LoadLogic MatchFtq.
From Huma Require Import HumaDutCsrIrq HumaDutRobDoneGrant HumaDutMatchFront HumaDutMatchF2B HumaDutMatchF2BMask HumaDutMatchF2BRead HumaDutMatchF2BEdge HumaDutMatchHold HumaDutMatchSource.
From Huma Require Import HumaDutIqCount HumaDutIqCountEdge HumaDutMatchDecodeBus.
From Huma Require Import HumaDutReadRoute.
From Huma Require Import HumaDutFrontCount HumaDutFrontCountEdge HumaDutMatchPipeEdge.
From Huma Require Import HumaDutPtabCount.
Module PtabCredit.
Definition r0 st:=flag st 262162.
Definition r1 st:=flag st 262258.
Definition used st:=PtabCount.size st + Z.b2z (r0 st) + Z.b2z (r1 st).
Definition sg (e:RV.expr):=VExprSystemTfCall VSystemTfSigned [e].
Definition ext w k:=sg (join 32 w (RV.lit (32-w) 0) (node k)).
Lemma stalled d st : observed d st -> used st=15 -> PhysicalGuard.read d st 168240 true.
Proof.
 intros H T.
 pose proof (proj2 (PhysicalPc.get _ _ H 268346 5 871 1083 ltac:(vm_compute;auto))) as P.
 pose proof (tap_bit _ _ H 262162 867 352 ltac:(vm_compute;auto)) as A.
 pose proof (tap_bit _ _ H 262258 867 448 ltac:(vm_compute;auto)) as B.
 assert (X:rd d st 168238=value 32 (15-Z.b2z (r1 st))).
 { apply (compute _ _ H 168238 32 15 83 (VExprBinOp VBinAdd (ext 5 268346) (ext 1 262162)) _
    ltac:(vm_compute;reflexivity)).
   unfold ev,ext,sg,join,RV.resize,RV.cast,node. cbn [evalExpr sfbits].
   unfold rd in P. unfold PhysicalGuard.read in A. rewrite P,A.
   unfold used,PtabCount.size,r0 in T. unfold r0.
   destruct (flag st 262162),(r1 st);cbn [Z.b2z] in T;
   first [replace (word st 268346) with 13 by lia |replace (word st 268346) with 14 by lia |replace (word st 268346) with 15 by lia];reflexivity. }
 assert (Y:rd d st 168239=value 32 15).
 { apply (compute _ _ H 168239 32 64 34 (VExprBinOp VBinAdd (sg (node 168238)) (ext 1 262258)) _
    ltac:(vm_compute;reflexivity)).
   unfold ev,ext,sg,join,RV.resize,RV.cast,node. cbn [evalExpr sfbits].
   unfold rd in X. unfold PhysicalGuard.read in B. rewrite X,B. unfold r1. destruct (flag st 262258);reflexivity. }
 apply (compute _ _ H 168240 1 102 51 (VExprBinOp VBinGe (sg (node 168239)) (sg (RV.lit 32 15))) _
   ltac:(vm_compute;reflexivity)).
 unfold ev,sg,RV.resize,RV.cast,node. cbn [evalExpr sfbits]. unfold rd in Y. rewrite Y. reflexivity.
Qed.
End PtabCredit.
