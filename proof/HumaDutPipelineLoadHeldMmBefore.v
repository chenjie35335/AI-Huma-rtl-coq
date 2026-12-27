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
From Huma Require Import HumaDutPipelineLoadHeldMmClock HumaDutPipelineLoadHeldMmFlag
 HumaDutPipelineLoadHeldMmCtl HumaDutPipelineLoadHeldMmAxi HumaDutPipelineLoadHeldMmPm
 HumaDutPipelinePeripheral HumaDutLoadHistory HumaDutGprOrigin HumaDutGprOriginMatch
 HumaDutSlots HumaDutPipelineLoadBoundary HumaDutExMulProduct HumaDutPipelineLoadExtract.
From Huma Require Import HumaDutPipelineLoadHeldMmFinal HumaDutPipelineLoadSplit
 HumaDutPipelineLoadHeldWindow HumaDutPipelineLoadHeldAutomatic HumaDutExLoadRetire.
From Huma Require Import HumaDutPipelineLoadHeldMmSplit HumaDutPipelineLoadHeldMmHistory
 HumaDutPipelineLoadHeldMmGates HumaDutPipelineLoadHeldMmReq HumaDutPipelineLoadHeldMmExact
 HumaDutExLoadPort HumaDutExLoadMeta HumaDutExLoadArray HumaDutExLoadAgUpdate HumaDutExLoadAgHistory
 HumaDutExLoadAgFinal HumaDutLoadHistory HumaDutPipelineLoadField HumaDutPipelinePulseFinal
 HumaDutPriority HumaDutStqFastTypeQNoA HumaDutLdEnable HumaDutLdOwnerHistory HumaDutStore.
From Huma Require Import HumaDutPipelineLoadHeldMmOwner HumaDutPipelineLoadHeldMmReduce
 HumaDutPipelineLoadHeldMmLdq HumaDutCapture HumaDutNpcDeepLdIqLsuSticky.
Import NativeStore PipelineLoadHeldMmReq.
From Huma Require Import HumaDutRobFlags HumaDutPipelineLoadHeldMmTimeout.
From Huma Require Import HumaDutPipelineLoadHeldMmUnc HumaDutPipelineLoadHeldMmUncEdge HumaDutPipelineLoadHeldMmUncRoute.
Module PipelineLoadHeldMmBefore.
Import PipelineLoadHeldMmUnc PipelineLoadHeldMmUncRoute.
Lemma capture init env s p:DutTrace.legal init env s (S p) ->
 let st:=fst(s p) in let z:=fst(s(S p)) in
 flag z 249033=true -> MatchDecodeBus.powered (env p)=true.
Proof.
 intros L st z. pose proof (DutEdge.previous _ _ _ _ L) as M.
 destruct (DutInput.at_edge _ _ _ _ M) as [g [H [I J]]]. fold st in H,I.
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [V E]].
 assert (Run:ev g st (node 2)=value 1 (Z.b2z (MatchDecodeBus.powered (env p)))).
 { destruct (J _ _ _ Retire.reset_row) as [v [B T]]. change (sfind 2 (env p)=value 1 v) in T.
   change (0<=v<2) in B. pose proof (eq_trans (I _ _ _ Retire.reset_row) T) as X.
   unfold MatchDecodeBus.powered,flag,word. rewrite T.
   assert (v=0 \/ v=1) as [->| ->] by lia;exact X. }
 assert (W157104:atwidth (ReadZero.L 157104 620 820) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D332331:drives (ReadZero.L 332331 621 1091) 1 (VExprCond (node 2) (node 157104) (RV.lit 1 0))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D332331) as W332331.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ (MatchDecodeBus.powered (env p)) _ 0 ltac:(lia) D332331 Run
  (PhysicalPc.get _ _ H _ _ _ _ W157104) ltac:(split;[lia|reflexivity])) as X332331. cbv [id] in X332331.
 assert (F249033:Capture.ff 1 (direct (ReadZero.L 249033 857 966) 1) (direct (ReadZero.L 332331 621 1091) 1)) by (vm_compute;repeat constructor;discriminate).
 pose proof (Capture.capture _ _ _ V E _ _ _ F249033) as Y249033.
 change (word z 249033=word st 332331) in Y249033.
 unfold flag at 1. rewrite Y249033,X332331. destruct (MatchDecodeBus.powered (env p));[reflexivity|discriminate].
Qed.
Lemma blocked d st (H:observed d st):fires st -> flag st 157114=false ->
 flag st 268369=false.
Proof.
 assert (W89879:atwidth (L 89879 287 110) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W157072:atwidth (L 157072 619 337) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W157081:atwidth (L 157081 42 373) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W157089:atwidth (L 157089 384 198) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W157091:atwidth (L 157091 565 54) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W157093:atwidth (L 157093 565 55) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W157102:atwidth (L 157102 579 914) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W157114:atwidth (L 157114 381 565) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W249032:atwidth (L 249032 857 965) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W249033:atwidth (L 249033 857 966) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D157082:drives (L 157082 95 68) 1 (VExprBinOp VBinLAnd (op (L 249033 857 966)) (op (L 157081 42 373)))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D157082) as W157082.
 pose proof (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D157082
   (tap_bit _ _ H _ _ _ W249033) (tap_bit _ _ H _ _ _ W157081))) as X157082. cbv [id] in X157082.
 assert (D157083:drives (L 157083 383 731) 1 (VExprBinOp VBinLOr (op (L 157082 95 68)) (op (L 157114 381 565)))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D157083) as W157083.
 pose proof (ReadRoute.bit_value _ _ _ _ (NpcDeepLdIqLsuSticky.logical_or _ _ _ _ _ _ _ H D157083
   (tap_bit _ _ H _ _ _ W157082) (tap_bit _ _ H _ _ _ W157114))) as X157083. cbv [id] in X157083.
 assert (D157090:drives (L 157090 386 180) 1 (VExprBinOp VBinLAnd (op (L 157083 383 731)) (op (L 157089 384 198)))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D157090) as W157090.
 pose proof (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D157090
   (tap_bit _ _ H _ _ _ W157083) (tap_bit _ _ H _ _ _ W157089))) as X157090. cbv [id] in X157090.
 assert (D157092:drives (L 157092 568 513) 1 (VExprBinOp VBinLAnd (op (L 157090 386 180)) (op (L 157091 565 54)))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D157092) as W157092.
 pose proof (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D157092
   (tap_bit _ _ H _ _ _ W157090) (tap_bit _ _ H _ _ _ W157091))) as X157092. cbv [id] in X157092.
 assert (D157094:drives (L 157094 570 630) 1 (VExprBinOp VBinLAnd (op (L 157092 568 513)) (op (L 157093 565 55)))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D157094) as W157094.
 pose proof (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D157094
   (tap_bit _ _ H _ _ _ W157092) (tap_bit _ _ H _ _ _ W157093))) as X157094. cbv [id] in X157094.
 assert (D157095:drives (L 157095 573 413) 1 (VExprCond (node 89879) (node 157094) (node 157083))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D157095) as W157095.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) D157095 (tap_bit _ _ H _ _ _ W89879)
  (PhysicalPc.get _ _ H _ _ _ _ W157094) (PhysicalPc.get _ _ H _ _ _ _ W157083)) as X157095. cbv [id] in X157095.
 assert (D157103:drives (L 157103 585 140) 1 (VExprBinOp VBinLAnd (op (L 157095 573 413)) (op (L 157102 579 914)))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D157103) as W157103.
 pose proof (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D157103
   (tap_bit _ _ H _ _ _ W157095) (tap_bit _ _ H _ _ _ W157102))) as X157103. cbv [id] in X157103.
 assert (D157104:drives (L 157104 620 820) 1 (VExprBinOp VBinLOr (op (L 157103 585 140)) (op (L 157072 619 337)))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D157104) as W157104.
 pose proof (ReadRoute.bit_value _ _ _ _ (NpcDeepLdIqLsuSticky.logical_or _ _ _ _ _ _ _ H D157104
   (tap_bit _ _ H _ _ _ W157103) (tap_bit _ _ H _ _ _ W157072))) as X157104. cbv [id] in X157104.
 assert (D157084:drives (L 157084 383 732) 1 (VExprCond (node 157114) (RV.lit 1 1) (node 249032))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D157084) as W157084.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 1 _ ltac:(lia) D157084 (tap_bit _ _ H _ _ _ W157114)
  ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ W249032)) as X157084. cbv [id] in X157084.
 assert (D157106:drives (L 157106 620 821) 1 (VExprCond (node 157072) (RV.lit 1 0) (node 157084))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D157106) as W157106.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 0 _ ltac:(lia) D157106 (tap_bit _ _ H _ _ _ W157072)
  ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ W157084)) as X157106. cbv [id] in X157106.
 assert (W268369:atwidth (L 268369 871 1106) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D94075:drives (L 94075 11 230) 1 (la (node 268369) (node 249033))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D94075) as W94075.
 pose proof (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D94075
   (tap_bit _ _ H _ _ _ W268369) (tap_bit _ _ H _ _ _ W249033))) as X94075. cbv [id] in X94075.
 assert (W157101:atwidth (L 157101 577 508) 1) by (vm_compute;repeat constructor;discriminate).
 assert (Inv157081:flag st 157081=negb (flag st 94075)).
 { apply ReadRoute.bit_value with (d:=d).
   assert (D:drives (L 157081 42 373) 1 (VExprUniOp VUniNot (node 94075))) by (vm_compute;reflexivity).
   apply (compute _ _ H _ _ _ _ _ _ D).
   pose proof (tap_bit _ _ H _ _ _ W94075) as T. cbv [id] in T.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. unfold PhysicalGuard.read in T.
   rewrite T. destruct (flag st 94075);reflexivity. }
 intros [A B] N. unfold flag in B. rewrite X157106 in B.
 destruct (flag st 157072) eqn:S;[discriminate B|].
 rewrite X157084,N in B. 
 rewrite X157104,orb_false_r,X157103 in A. apply andb_prop in A as [A _].
 unfold flag in A. rewrite X157095 in A.
 assert (T:flag st 157083=true).
 { destruct (flag st 89879);[|exact A].
   change (flag st 157094=true) in A. rewrite X157094,X157092,X157090 in A.
   exact (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ A)))))). }
 rewrite X157083,N,orb_false_r,X157082,Inv157081,X94075 in T.
 destruct (flag st 249033);[|discriminate T]. destruct (flag st 268369);[discriminate T|reflexivity].
Qed.
Lemma before init env s u v:DutTrace.legal init env s u -> fires (fst(s u)) -> last s u v ->
 forall r,(v<r<=u)%nat -> MatchDecodeBus.powered (env (r-1)%nat)=true /\ flag (fst(s r)) 268369=false.
Proof.
 induction u as [|p IH];intros L F [T [K G]] r R;[lia|].
 pose proof (G (S p) ltac:(lia)) as X.
 destruct (Frame.at_edge _ _ _ _ L) as [g H].
 destruct (PipelineLoadHeldMmUnc.prior _ _ H F X) as [A B].
 destruct (Nat.eq_dec r (S p)) as [->|N].
 - replace (S p-1)%nat with p by lia. split;[exact (capture _ _ _ _ L A)|exact (blocked _ _ H F X)].
 - destruct (PipelineLoadHeldMmUncEdge.step _ _ _ _ L A B) as [Y [V [W Z]]].
   refine (IH (DutEdge.previous _ _ _ _ L) (conj V W) _ r ltac:(lia)).
   split;[lia|split;[exact K|intros;apply G;lia]].
Qed.
End PipelineLoadHeldMmBefore.
