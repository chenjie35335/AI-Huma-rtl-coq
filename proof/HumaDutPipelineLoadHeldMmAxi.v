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
From Huma Require Import HumaDutStore HumaDutArbBus HumaDutPipelineLoadHeldMmExt.
From Huma Require Import HumaDutPipelineLoadHeldMmPm HumaDutPipelineLoadExtract.
Module PipelineLoadHeldMmAxi.
Import NativeStore ArbBus PipelineLoadHeldMmExt PipelineLoadHeldMmPm PipelineLoadExtract.
Lemma gates d st (H:observed d st):
 let i:=word st 271545 in 0<=i<8 /\
 PhysicalGuard.read d st 280535 (i=?0) /\ PhysicalGuard.read d st 280534 (i=?1) /\
 PhysicalGuard.read d st 280533 (i=?4) /\ PhysicalGuard.read d st 280532 (i=?5).
Proof.
 assert (W:atwidth (L 271545 874 293) 3) by (vm_compute;repeat constructor;discriminate).
 assert (A:drives (L 280535 16 900) 1 (VExprUniOp VUniNot (node 271545))) by (vm_compute;reflexivity).
 assert (B:drives (L 280534 16 899) 1 (VExprBinOp VBinEq (node 271545) (RV.lit 3 1))) by (vm_compute;reflexivity).
 assert (C:drives (L 280533 16 898) 1 (VExprBinOp VBinEq (node 271545) (RV.lit 3 4))) by (vm_compute;reflexivity).
 assert (D:drives (L 280532 16 897) 1 (VExprBinOp VBinEq (node 271545) (RV.lit 3 5))) by (vm_compute;reflexivity).
 destruct (PhysicalPc.get _ _ H _ _ _ _ W) as [Q R]. cbv [id] in Q,R.
 change (0<=word st 271545<8) in Q. unfold rd in R. cbv zeta. split;[exact Q|].
 split;[apply (compute _ _ H _ _ _ _ _ _ A)|split;[apply (compute _ _ H _ _ _ _ _ _ B)|
 split;[apply (compute _ _ H _ _ _ _ _ _ C)|apply (compute _ _ H _ _ _ _ _ _ D)]]].
 all:unfold ev,node,RV.resize,RV.cast;cbn [evalExpr];rewrite R;set (i:=word st 271545) in *;
 assert (i=0 \/ i=1 \/ i=2 \/ i=3 \/ i=4 \/ i=5 \/ i=6 \/ i=7) as Cases by lia;
 destruct Cases as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]];reflexivity.
Qed.
Definition convert i x:=decode i (extend 8 x) (extend 16 x) (bitSlice x 0 8) (bitSlice x 0 16) (bitSlice x 0 32).
Theorem formatted init env s p:DutTrace.legal init env s p ->
 let st:=fst(s p) in word st 280531=convert (word st 271545) (word st 268488).
Proof.
 intros L st. destruct (ExLoadMux.frame _ _ _ _ L) as [d [H U]]. fold st in H,U.
 destruct (gates _ _ H) as [Q[A[B[C D]]]].
 assert (W:atwidth src 512) by (vm_compute;repeat constructor;discriminate).
 destruct (prepared true _ W) as [V X]. destruct (prepared false _ W) as [Y Z0].
 assert (R:valid raw) by (cbv [raw valid proper t Bus.page Bus.index size key offset];split;[lia|split;[exact W|repeat split;lia]]).
 pose proof (evaluate _ _ _ H V) as P1. pose proof (evaluate _ _ _ H Y) as P2.
 pose proof (evaluate _ _ _ H X) as P3. pose proof (evaluate _ _ _ H Z0) as P4.
 rewrite signed in P1,P2. rewrite unsigned in P3,P4.
 exact (selected _ _ H U _ _ _ _ _ _ _ _ _ _ _ mapping Q A B C D P1 P2 P3 P4 (evaluate _ _ _ H R)).
Qed.
End PipelineLoadHeldMmAxi.
