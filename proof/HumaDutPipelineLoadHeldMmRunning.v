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
From Huma Require Import HumaDutPipelineLoadHeldMmUncStart HumaDutPipelineLoadHeldMmUncRoute.
From Huma Require Import HumaDutPipelineLoadHeldMmGap HumaDutPipelineLoadHeldMmControl HumaDutPipelineLoadHeldMmIndex HumaDutPipelineLoadHeldMmAg.
From Huma Require Import HumaDutPipelineLoadHeldMmUnc HumaDutPipelineLoadHeldMmUncEdge HumaDutEdge HumaDutLdOwnerUpdate HumaDutPipelineLoadHeldMmUncFinal.
From Huma Require Import HumaDutPipelineLoadHeldMmWait.
From Huma Require Import HumaDutPipelineLoadHeldMmSame HumaDutPipelineLoadHeldWindow HumaDutNpcDeepLdIqLsuBack HumaDutNpcDeepLdAg.
From Huma Require Import HumaDutPipelineLoadHeldMmRace.
From Huma Require Import HumaDutPipelineLoadHeldMmCollision HumaDutPipelineLoadHeldMmStop.
From Huma Require Import HumaDutPipelineLoadHeldMmAborted HumaDutPipelineLoadHeldMmBefore HumaDutPipelineLoadHeldMmResident HumaDutPipelineLoadHeldMmTimeout HumaDutNpcDeepLdFlush.
From Huma Require Import HumaDutPipelineLoadHeldMmDead HumaDutNpcDeepLdGate.
From Huma Require Import HumaDutPipelineLoadHeldMmHold HumaDutNpcDeepLdCut.
Module PipelineLoadHeldMmRunning.
Import PipelineLoadHeldMmUnc PipelineLoadHeldMmLdq PipelineLoadHeldMmUncRoute PipelineLoadHeldMmHold.
Local Opaque NpcDeepLdGate.route.
Definition active st q:=flag st 249033=true /\ flag st 249032=true /\ word st 249031=q.
Lemma advance init env s p:DutTrace.legal init env s (S p) ->
 let st:=fst(s p) in MatchDecodeBus.powered (env p)=true -> fires st ->
 active (fst(s(S p))) (if flag st 157114 then idx st else word st 249031).
Proof.
 intros L st U F. unfold active. split;[rewrite (PipelineLoadHeldMmHold.capture _ _ _ _ L U);exact (proj1 F)|].
 split;[|exact (PipelineLoadHeldMmIndex.index _ _ _ _ L F)].
 set (z:=fst(s(S p))). destruct F as [R W].
 pose proof (DutEdge.previous _ _ _ _ L) as M.
 destruct (DutInput.at_edge _ _ _ _ M) as [g [H [I J]]]. fold st in H,I.
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [V E]].
 assert (Run:ev g st (node 2)=value 1 (Z.b2z (MatchDecodeBus.powered (env p)))).
 { destruct (J _ _ _ Retire.reset_row) as [v [B T]]. change (sfind 2 (env p)=value 1 v) in T.
   change (0<=v<2) in B. pose proof (eq_trans (I _ _ _ Retire.reset_row) T) as X.
   unfold MatchDecodeBus.powered,flag,word. rewrite T.
   assert (v=0 \/ v=1) as [->| ->] by lia;exact X. }
 assert (W157072:atwidth (ReadZero.L 157072 619 337) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W157104:atwidth (ReadZero.L 157104 620 820) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W157109:atwidth (ReadZero.L 157109 620 824) 3) by (vm_compute;repeat constructor;discriminate).
 assert (W157114:atwidth (ReadZero.L 157114 381 565) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W249030:atwidth (ReadZero.L 249030 857 963) 3) by (vm_compute;repeat constructor;discriminate).
 assert (W249032:atwidth (ReadZero.L 249032 857 965) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D157110:drives (ReadZero.L 157110 620 825) 1 (VExprBinOp VBinLOr (op (ReadZero.L 157114 381 565)) (op (ReadZero.L 157072 619 337)))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D157110) as W157110.
 pose proof (ReadRoute.bit_value _ _ _ _ (NpcDeepLdIqLsuSticky.logical_or _ _ _ _ _ _ _ H D157110
   (tap_bit _ _ H _ _ _ W157114) (tap_bit _ _ H _ _ _ W157072))) as X157110. cbv [id] in X157110.
 assert (D157084:drives (ReadZero.L 157084 383 732) 1 (VExprCond (node 157114) (RV.lit 1 1) (node 249032))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D157084) as W157084.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 1 _ ltac:(lia) D157084 (tap_bit _ _ H _ _ _ W157114)
  ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ W249032)) as X157084. cbv [id] in X157084.
 assert (D157106:drives (ReadZero.L 157106 620 821) 1 (VExprCond (node 157072) (RV.lit 1 0) (node 157084))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D157106) as W157106.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 0 _ ltac:(lia) D157106 (tap_bit _ _ H _ _ _ W157072)
  ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ W157084)) as X157106. cbv [id] in X157106.
 assert (D332331:drives (ReadZero.L 332331 621 1091) 1 (VExprCond (node 2) (node 157104) (RV.lit 1 0))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D332331) as W332331.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ (MatchDecodeBus.powered (env p)) _ 0 ltac:(lia) D332331 Run
  (PhysicalPc.get _ _ H _ _ _ _ W157104) ltac:(split;[lia|reflexivity])) as X332331. cbv [id] in X332331.
 assert (D332330:drives (ReadZero.L 332330 621 1096) 1 (VExprCond (node 157110) (node 157106) (node 249032))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D332330) as W332330.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) D332330 (tap_bit _ _ H _ _ _ W157110)
  (PhysicalPc.get _ _ H _ _ _ _ W157106) (PhysicalPc.get _ _ H _ _ _ _ W249032)) as X332330. cbv [id] in X332330.
 assert (D332325:drives (ReadZero.L 332325 621 1093) 3 (VExprCond (node 157110) (node 157109) (node 249030))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D332325) as W332325.
 pose proof (ExLoadResponse.conditional _ _ H _ 3 _ _ _ _ _ _ ltac:(lia) D332325 (tap_bit _ _ H _ _ _ W157110)
  (PhysicalPc.get _ _ H _ _ _ _ W157109) (PhysicalPc.get _ _ H _ _ _ _ W249030)) as X332325. cbv [id] in X332325.
 assert (F249033:Capture.ff 1 (direct (ReadZero.L 249033 857 966) 1) (direct (ReadZero.L 332331 621 1091) 1)) by (vm_compute;repeat constructor;discriminate).
 pose proof (Capture.capture _ _ _ V E _ _ _ F249033) as Y249033.
 change (word z 249033=word st 332331) in Y249033.
 assert (F249032:Capture.ff 1 (direct (ReadZero.L 249032 857 965) 1) (direct (ReadZero.L 332330 621 1096) 1)) by (vm_compute;repeat constructor;discriminate).
 pose proof (Capture.capture _ _ _ V E _ _ _ F249032) as Y249032.
 change (word z 249032=word st 332330) in Y249032.
 assert (F249030:Capture.ff 3 (direct (ReadZero.L 249030 857 963) 3) (direct (ReadZero.L 332325 621 1093) 3)) by (vm_compute;repeat constructor;discriminate).
 pose proof (Capture.capture _ _ _ V E _ _ _ F249030) as Y249030.
 change (word z 249030=word st 332325) in Y249030.
 unfold flag at 1. rewrite Y249032,X332330. destruct (flag st 157110) eqn:D;[exact W|].
 symmetry in X157110. apply orb_false_iff in X157110 as [A B].
 unfold flag in W. rewrite X157106,B,X157084,A in W. exact W.
Qed.
Definition hazard st q:=flag st 89879=true \/ (flag st 236994=true /\
 flag st (id (NpcDeepLdGate.dead (NpcDeepLdGate.route q)))=true).
Lemma running d st q:observed d st -> active st q -> flag st 268369=false ->
 flag st 157114=false /\ (hazard st q \/ fires st).
Proof.
 intros H [U [A0 Eq]] N.
 pose proof (proj1 (hold _ _ H U N)) as Off. split;[exact Off|].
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
 assert (W157094:atwidth (L 157094 570 630) 1) by (vm_compute;repeat constructor;discriminate).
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
 assert (W129143:atwidth (L 129143 541 200) 6) by (vm_compute;repeat constructor;discriminate).
 assert (W249031:atwidth (L 249031 857 964) 6) by (vm_compute;repeat constructor;discriminate).
 assert (D157087:drives (L 157087 551 257) 6 (VExprCond (node 157114) (node 129143) (node 249031))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D157087) as W157087.
 pose proof (ExLoadResponse.conditional _ _ H _ 6 _ _ _ _ _ _ ltac:(lia) D157087 (tap_bit _ _ H _ _ _ W157114)
  (PhysicalPc.get _ _ H _ _ _ _ W129143) (PhysicalPc.get _ _ H _ _ _ _ W249031)) as X157087. cbv [id] in X157087.
 assert (W157101:atwidth (L 157101 577 508) 1) by (vm_compute;repeat constructor;discriminate).
 assert (Inv157102:flag st 157102=negb (flag st 157101)).
 { apply ReadRoute.bit_value with (d:=d).
   assert (D:drives (L 157102 579 914) 1 (VExprUniOp VUniNot (node 157101))) by (vm_compute;reflexivity).
   apply (compute _ _ H _ _ _ _ _ _ D).
   pose proof (tap_bit _ _ H _ _ _ W157101) as T. cbv [id] in T.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. unfold PhysicalGuard.read in T.
   rewrite T. destruct (flag st 157101);reflexivity. }
 assert (W236994:atwidth (L 236994 849 1022) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W157097:atwidth (L 157097 565 56) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W157099:atwidth (L 157099 568 514) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D157096:drives (L 157096 575 307) 1 (la (node 236994) (node 157095))) by (vm_compute;reflexivity).
 pose proof (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D157096
   (tap_bit _ _ H _ _ _ W236994) (tap_bit _ _ H _ _ _ W157095))) as X157096. cbv [id] in X157096.
 pose proof (width_of _ _ _ D157096) as W157096.
 assert (D157100:drives (L 157100 570 631) 1 (VExprCond (node 157084) (node 157097) (node 157099))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D157100) as W157100.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) D157100 (tap_bit _ _ H _ _ _ W157084)
   (PhysicalPc.get _ _ H _ _ _ _ W157097) (PhysicalPc.get _ _ H _ _ _ _ W157099)) as X157100. cbv [id] in X157100.
 assert (D157101:drives (L 157101 577 508) 1 (la (node 157096) (node 157100))) by (vm_compute;reflexivity).
 pose proof (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D157101
   (tap_bit _ _ H _ _ _ W157096) (tap_bit _ _ H _ _ _ W157100))) as X157101. cbv [id] in X157101.
 assert (W268369:atwidth (L 268369 871 1106) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D94075:drives (L 94075 11 230) 1 (la (node 268369) (node 249033))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D94075) as W94075.
 pose proof (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D94075
   (tap_bit _ _ H _ _ _ W268369) (tap_bit _ _ H _ _ _ W249033))) as X94075. cbv [id] in X94075.
 assert (Inv157081:flag st 157081=negb (flag st 94075)).
 { apply ReadRoute.bit_value with (d:=d).
   assert (D:drives (L 157081 42 373) 1 (VExprUniOp VUniNot (node 94075))) by (vm_compute;reflexivity).
   apply (compute _ _ H _ _ _ _ _ _ D).
   pose proof (tap_bit _ _ H _ _ _ W94075) as T. cbv [id] in T.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. unfold PhysicalGuard.read in T.
   rewrite T. destruct (flag st 94075);reflexivity. }
 assert (W157069:atwidth (L 157069 445 879) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W157071:atwidth (L 157071 618 8) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D157072:drives (L 157072 619 337) 1 (la (node 157069) (node 157071))) by (vm_compute;reflexivity).
 pose proof (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D157072
   (tap_bit _ _ H _ _ _ W157069) (tap_bit _ _ H _ _ _ W157071))) as X157072. cbv [id] in X157072.
 assert (Inv157071:flag st 157071=negb (flag st 157103)).
 { apply ReadRoute.bit_value with (d:=d).
   assert (D:drives (L 157071 618 8) 1 (VExprUniOp VUniNot (node 157103))) by (vm_compute;reflexivity).
   apply (compute _ _ H _ _ _ _ _ _ D).
   pose proof (tap_bit _ _ H _ _ _ W157103) as T. cbv [id] in T.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. unfold PhysicalGuard.read in T.
   rewrite T. destruct (flag st 157103);reflexivity. }
 assert (S0:flag st 157084=true).
 { unfold flag. rewrite X157084,Off. exact A0. }
 destruct (flag st 89879) eqn:Flush;[left;left;exact Flush|].
 assert (V:flag st 157095=true).
 { unfold flag. rewrite X157095. change (flag st 157083=true).
   rewrite X157083,X157082,U,Inv157081,X94075,N. reflexivity. }
 destruct (flag st 157101) eqn:K.
 - left. right. symmetry in X157101. apply andb_prop in X157101 as [Y Z].
   rewrite X157096 in Y. split;[exact (proj1 (andb_prop _ _ Y))|].
   pose proof (PipelineLoadHeldMmDead.tested _ _ H) as T. rewrite X157087,Off,Eq in T.
   unfold flag in Z. rewrite X157100,S0 in Z. rewrite <-T. exact Z.
 - right. assert (G:flag st 157103=true) by (rewrite X157103,Inv157102,V;reflexivity).
   split;[rewrite X157104,G;reflexivity|]. unfold flag. rewrite X157106,X157072,Inv157071,G,andb_false_r. exact S0.
Qed.
End PipelineLoadHeldMmRunning.
