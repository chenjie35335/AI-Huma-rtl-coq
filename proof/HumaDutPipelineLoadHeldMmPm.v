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
Module PipelineLoadHeldMmPm.
Import NativeStore ArbBus PipelineLoadHeldMmExt.
Definition choose a b c e r:=
 let bits:=join 4 2 (join 2 1 (node 280535) (node 280534)) (join 2 1 (node 280533) (node 280532)) in
 let sel:=fun i=>VExprPriSelectConstRange bits (RV.num i) (RV.num i) in
 VExprCond (VExprBinOp VBinBAnd bits (VExprBinOp VBinSub bits (RV.lit 4 1))) (node 367489)
 (VExprCond (sel 3) a (VExprCond (sel 2) b (VExprCond (sel 1) c (VExprCond (sel 0) e r)))).
Definition src:=L 268488 871 1225.
Definition mux:=L 280531 67 412.
Definition raw:=Wire 32 (t src 512 0).
Lemma mapping:drives mux 32 (choose (expr (sext true src)) (expr (sext false src)) (expr (zext true src))
 (expr (zext false src)) (expr raw)).
Proof. vm_compute;reflexivity. Qed.
Definition decode n (a:Z) b c e r:=if n=?0 then a else if n=?1 then b else if n=?4 then c else if n=?5 then e else r.
Lemma selected d st (H:observed d st) (U:routed d st) a b c e r x y z m n j:
 drives mux 32 (choose a b c e r) -> 0<=j<8 ->
 PhysicalGuard.read d st 280535 (j=?0) -> PhysicalGuard.read d st 280534 (j=?1) ->
 PhysicalGuard.read d st 280533 (j=?4) -> PhysicalGuard.read d st 280532 (j=?5) ->
 good d st 32 a x -> good d st 32 b y -> good d st 32 c z -> good d st 32 e m -> good d st 32 r n ->
 word st 280531=decode j x y z m n.
Proof.
 intros D B A1 A2 A3 A4 [Bx X] [By Y] [Bz Z0] [Bm M] [Bn N].
 assert (I:input_at 367489 2 616) by (vm_compute;reflexivity).
 destruct (U _ _ _ I) as [u T].
 apply (ExLoadMux.write _ _ H mux _ _ (width_of _ _ _ D)).
 apply (compute _ _ H _ _ _ _ _ _ D). apply Pack.resize_same;[lia|unfold decode;repeat destruct (_=?_);assumption|].
 unfold choose,join,ev,RV.cast,node. cbn [evalExpr]. unfold PhysicalGuard.read in A1,A2,A3,A4.
 unfold rd in T. unfold ev in X,Y,Z0,M,N. rewrite A1,A2,A3,A4,X,Y,Z0,M,N,T.
 assert (j=0 \/ j=1 \/ j=2 \/ j=3 \/ j=4 \/ j=5 \/ j=6 \/ j=7) by lia.
 destruct H0 as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]];reflexivity.
Qed.
End PipelineLoadHeldMmPm.
