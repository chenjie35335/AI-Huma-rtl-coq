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
From Huma Require Import HumaDutPipelineLoadHeldMmUncFinal HumaDutPipelineLoadHeldMmUncRoute.
From Huma Require Import HumaDutPipelineLoadHeldMmGap HumaDutPipelineLoadHeldMmUnc HumaDutPipelineLoadHeldMmUncEdge
 HumaDutPipelineLoadHeldMmUncStart HumaDutPipelineLoadHeldMmFlag HumaDutLdOwnerUpdate.
Module PipelineLoadHeldMmIndex.
Import PipelineLoadHeldMmUnc PipelineLoadHeldMmLdq PipelineLoadHeldMmUncRoute.
Lemma index init env s p:DutTrace.legal init env s (S p) ->
 let st:=fst(s p) in fires st ->
 word (fst(s(S p))) 249031=if flag st 157114 then idx st else word st 249031.
Proof.
 intros Leg st [_ B]. destruct (DutEdge.at_edge _ _ _ _ Leg) as [d [V E]].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ Leg)) as [g H]. fold st in H.
 assert (W129143:atwidth (L 129143 541 200) 6) by (vm_compute;repeat constructor;discriminate).
 assert (W157072:atwidth (L 157072 619 337) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W157084:atwidth (L 157084 383 732) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W157114:atwidth (L 157114 381 565) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W247224:atwidth (L 247224 856 714) 6) by (vm_compute;repeat constructor;discriminate).
 assert (W249031:atwidth (L 249031 857 964) 6) by (vm_compute;repeat constructor;discriminate).
 assert (D157106:drives (L 157106 620 821) 1 (VExprCond (node 157072) (RV.lit 1 0) (node 157084))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D157106) as W157106.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 0 _ ltac:(lia) D157106 (tap_bit _ _ H _ _ _ W157072)
  ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ W157084)) as X157106. cbv [id] in X157106.
 assert (D157110:drives (L 157110 620 825) 1 (VExprBinOp VBinLOr (op (L 157114 381 565)) (op (L 157072 619 337)))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D157110) as W157110.
 pose proof (ReadRoute.bit_value _ _ _ _ (NpcDeepLdIqLsuSticky.logical_or _ _ _ _ _ _ _ H D157110
   (tap_bit _ _ H _ _ _ W157114) (tap_bit _ _ H _ _ _ W157072))) as X157110. cbv [id] in X157110.
 assert (D157087:drives (L 157087 551 257) 6 (VExprCond (node 157114) (node 129143) (node 249031))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D157087) as W157087.
 pose proof (ExLoadResponse.conditional _ _ H _ 6 _ _ _ _ _ _ ltac:(lia) D157087 (tap_bit _ _ H _ _ _ W157114)
  (PhysicalPc.get _ _ H _ _ _ _ W129143) (PhysicalPc.get _ _ H _ _ _ _ W249031)) as X157087. cbv [id] in X157087.
 assert (D157111:drives (L 157111 620 826) 6 (VExprCond (node 157072) (node 247224) (node 157087))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D157111) as W157111.
 pose proof (ExLoadResponse.conditional _ _ H _ 6 _ _ _ _ _ _ ltac:(lia) D157111 (tap_bit _ _ H _ _ _ W157072)
  (PhysicalPc.get _ _ H _ _ _ _ W247224) (PhysicalPc.get _ _ H _ _ _ _ W157087)) as X157111. cbv [id] in X157111.
 assert (D332329:drives (L 332329 621 1097) 6 (VExprCond (node 157110) (node 157111) (node 249031))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D332329) as W332329.
 pose proof (ExLoadResponse.conditional _ _ H _ 6 _ _ _ _ _ _ ltac:(lia) D332329 (tap_bit _ _ H _ _ _ W157110)
  (PhysicalPc.get _ _ H _ _ _ _ W157111) (PhysicalPc.get _ _ H _ _ _ _ W249031)) as X332329. cbv [id] in X332329.
 assert (F:Capture.ff 6 (direct (L 249031 857 964) 6) (direct (L 332329 621 1097) 6)) by (vm_compute;repeat constructor;discriminate).
 pose proof (Capture.capture _ _ _ V E _ _ _ F) as Y.
 change (word (fst(s(S p))) 249031=word st 332329) in Y.
 rewrite Y,X332329,X157110,X157111,X157087. unfold flag in B. rewrite X157106 in B.
 destruct (flag st 157072);[discriminate B|]. destruct (flag st 157114);reflexivity.
Qed.
Lemma last_slot init env s p v:DutTrace.legal init env s (S p) ->
 flag (fst(s(S p))) 249033=true -> flag (fst(s(S p))) 249032=true ->
 last s p v -> word (fst(s(S p))) 249031=idx (fst(s v)).
Proof.
 induction p as [|p IH];intros Leg V A [T [K G]].
 - destruct (PipelineLoadHeldMmUncEdge.step _ _ _ _ Leg V A) as [P _]. lia.
 - destruct (PipelineLoadHeldMmUncEdge.step _ _ _ _ Leg V A) as [P [J [R _]]].
   rewrite (index _ _ _ _ Leg (conj J R)).
   destruct (Nat.eq_dec v (S p)) as [->|N];[rewrite K;reflexivity|].
   pose proof (G (S p) ltac:(lia)) as D. rewrite D.
   pose proof (DutEdge.previous _ _ _ _ Leg) as M. destruct (Frame.at_edge _ _ _ _ M) as [d H].
   destruct (prior _ _ H (conj J R) D) as [X Y].
   apply (IH M X Y). split;[lia|split;[exact K|intros;apply G;lia]].
Qed.
End PipelineLoadHeldMmIndex.
