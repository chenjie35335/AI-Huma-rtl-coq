From Huma Require Import HumaDutResultCheck.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaNative HumaDutBus HumaDutPack HumaDutLdOwnerPins HumaDutExLoadAgPins
 HumaDutExLoadArray.
Import ReadZero Bus Pack LdOwnerPins ExLoadAgPins.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.
From Huma Require Import HumaDutNpcDeepLdWires HumaDutNpcDeepLdEval HumaDutNpcBankCheck.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutExLoadBank HumaDutReadBank HumaDutNpcDeepLdIqLsuResult.

From Huma Require Import HumaDutNpcDeepLdIqLsuDataPins HumaDutNpcDeepLdIqLsuDataGate HumaDutExLoadMux.
From Huma Require Import HumaDutNpcDeepLdIqLsuBank HumaDutNpcDeepLdEligible HumaDutPipelineLoadWordMux
 HumaDutGuard HumaDutLoadCore HumaDutNpcDeepLdKeep HumaDutLdOwnerRead.
From Huma Require Import HumaDutNpcDeepLdResponse HumaDutNpcDeepLdMask HumaDutNpcDeepLdWrite
 HumaDutNpcDeepLdIqLsuClean HumaDutPipelineLoadChannel HumaDutExLoadQueue
 HumaDutTrace HumaDutWbRobRetained HumaDutExLoadAgIssue HumaDutExLoadLast.
From Huma Require Import HumaDutNpcDeepLdIqS2Record HumaDutInput HumaDutRetire HumaDutMatchDecodeBus
 HumaDutExLoadResponse HumaDutReadRoute HumaDutPipelineLoadDevicePort HumaDutNpcDeepLdWindow HumaDutNpcDeepLdState.
From Huma Require Import HumaDutEdge HumaNative HumaDutSelect. 
Import LoadLogic ExLoadMux NpcDeepLdEval NpcBankCheck Select.
From Huma Require Import HumaDutMatchFtqLogic HumaDutStore.
Import NativeStore MatchFtqBus.
From Huma Require Import HumaDutLoadAddress HumaDutStqWrite HumaDutCapture.
Import StqWrite.
Module PipelineLoadHeldMmLlcShift.
Definition hi:=tap_expr 2 (Tap 194537 625 (Some 621) 448 210).
Definition shift:=VExprBinOp VBinShl (RV.cast 184 (node 194564))
 (VExprBinOp VBinMul (tap_expr 2 (Tap 194559 3 (Some 0) 451 581)) (RV.num 46)).
Definition inv:=VExprUniOp VUniNeg (RV.resize 3 (join 3 2 (RV.lit 1 0) hi)).
Lemma eq_value x y : value 184 x=value 184 y -> x=y.
Proof. intro E;inversion E;reflexivity. Qed.
Lemma offset d st (H:observed d st):
 cut (word st 194537) 621 2<>3 -> cut (word st 194565) 1 4=0.
Proof.
 assert (A:drives (L 194559 451 581) 3 inv) by (vm_compute;reflexivity).
 assert (B:drives (L 194564 456 36) 46 (VExprCond (node 194562) (RV.lit 46 (2^46-1)) (RV.lit 46 0))) by (vm_compute;reflexivity).
 assert (C:drives (L 194565 457 948) 184 shift) by (vm_compute;reflexivity).
 assert (T:Bus.proper 2 (Tap 194537 625 (Some 621) 448 210)) by (vm_compute;repeat constructor;discriminate).
 destruct (good_tap _ _ H 2 _ ltac:(lia) T) as [Q E].
 set (m:=cut (word st 194537) 621 2).
 change (0<=m<4) in Q. change (ev d st hi=value 2 m) in E.
 fold m. intro N.
 assert (D:rd d st 194559=value 3 (7-m)).
 { apply (compute _ _ H _ _ _ _ _ _ A). unfold ev,inv,join,RV.resize,RV.cast. cbn [evalExpr sfbits].
   unfold ev in E. rewrite E. assert (m=0 \/ m=1 \/ m=2) as [R|[R|R]] by lia;rewrite R;reflexivity. }

 assert (W:atwidth (L 194562 454 341) 1) by (vm_compute;repeat constructor;discriminate).
 pose proof (tap_bit _ _ H _ _ _ W) as U. cbv [id] in U.
 assert (Y:rd d st 194564=value 46 (if flag st 194562 then 2^46-1 else 0)).
 { apply (compute _ _ H _ _ _ _ _ _ B). unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in U. rewrite U.
   destruct (flag st 194562);reflexivity. }
 assert (V:rd d st 194565=value 184 (if flag st 194562 then Z.shiftl (2^46-1) ((3-m)*46) else 0)).
 { apply (compute _ _ H _ _ _ _ _ _ C).
   change (ev d st (RV.resize 184 (VExprBinOp VBinShl (RV.cast 184 (node 194564))
     (VExprBinOp VBinMul (VExprPriSelectConstRange (node 194559) (RV.num 1) (RV.num 0)) (RV.num 46))))=value 184 (if flag st 194562 then Z.shiftl (2^46-1) ((3-m)*46) else 0)).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold rd in D,Y. rewrite D,Y.
   assert (m=0 \/ m=1 \/ m=2) as [R|[R|R]] by lia;rewrite R;destruct (flag st 194562);reflexivity. }
 pose proof (proj2 (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ C))) as Z0. cbv [id] in Z0. rewrite Z0 in V. rewrite (eq_value _ _ V).
 assert (m=0 \/ m=1 \/ m=2) as [R|[R|R]] by lia;rewrite R;destruct (flag st 194562);reflexivity.
Qed.
End PipelineLoadHeldMmLlcShift.
