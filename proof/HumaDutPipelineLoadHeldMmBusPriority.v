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
From Huma Require Import HumaDutPipelineLoadHeldMmGates HumaDutPipelineLoadHeldMmLatch
 HumaDutPipelineLoadHeldMmBusy HumaDutPipelineLoadHeldMmDone HumaDutPipelineLoadHeldMmClock HumaDutStore.
From Huma Require Import HumaDutPipelineLoadHeldMmHistory HumaDutCapture.
Import NativeStore NpcDeepLdIqS2Record.
Module PipelineLoadHeldMmBusPriority.
Lemma exclude d st (H:observed d st):
 flag st 194619=true ->
 (flag st 268490=true -> word st 268489=0) ->
 (word st 268598<>0 -> word st 268608=0) ->
 flag st 268490=false /\ flag st 194941=false.
Proof.
 assert (W194618:atwidth (L 194618 502 220) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W194335:atwidth (L 194335 156 844) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D194619:drives (L 194619 502 812) 1 (VExprBinOp VBinLAnd (node 194618) (node 194335))) by (vm_compute;reflexivity).
 assert (X194619:flag st 194619=flag st 194618 && flag st 194335).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D194619).
   pose proof (tap_bit _ _ H _ _ _ W194618) as T194618. cbv [id] in T194618. unfold PhysicalGuard.read in T194618.
   pose proof (tap_bit _ _ H _ _ _ W194335) as T194335. cbv [id] in T194335. unfold PhysicalGuard.read in T194335.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T194618,T194335. destruct (flag st 194618),(flag st 194335);reflexivity. }
 assert (W194334:atwidth (L 194334 134 9) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W268479:atwidth (L 268479 871 1216) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D194335:drives (L 194335 156 844) 1 (VExprBinOp VBinLAnd (node 194334) (node 268479))) by (vm_compute;reflexivity).
 assert (X194335:flag st 194335=flag st 194334 && flag st 268479).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D194335).
   pose proof (tap_bit _ _ H _ _ _ W194334) as T194334. cbv [id] in T194334. unfold PhysicalGuard.read in T194334.
   pose proof (tap_bit _ _ H _ _ _ W268479) as T268479. cbv [id] in T268479. unfold PhysicalGuard.read in T268479.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T194334,T268479. destruct (flag st 194334),(flag st 268479);reflexivity. }
 assert (W194332:atwidth (L 194332 117 441) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W194333:atwidth (L 194333 132 586) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D194334:drives (L 194334 134 9) 1 (VExprBinOp VBinLAnd (node 194332) (node 194333))) by (vm_compute;reflexivity).
 assert (X194334:flag st 194334=flag st 194332 && flag st 194333).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D194334).
   pose proof (tap_bit _ _ H _ _ _ W194332) as T194332. cbv [id] in T194332. unfold PhysicalGuard.read in T194332.
   pose proof (tap_bit _ _ H _ _ _ W194333) as T194333. cbv [id] in T194333. unfold PhysicalGuard.read in T194333.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T194332,T194333. destruct (flag st 194332),(flag st 194333);reflexivity. }
 assert (W194328:atwidth (L 194328 130 382) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D194333:drives (L 194333 132 586) 1 (VExprUniOp VUniNot (node 194328))) by (vm_compute;reflexivity).
 assert (X194333:flag st 194333=negb (flag st 194328)).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D194333).
   pose proof (tap_bit _ _ H _ _ _ W194328) as T194328. cbv [id] in T194328. unfold PhysicalGuard.read in T194328.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T194328. destruct (flag st 194328);reflexivity. }
 assert (W194325:atwidth (L 194325 128 287) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W194326:atwidth (L 194326 106 524) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D194328:drives (L 194328 130 382) 1 (VExprBinOp VBinLOr (node 194325) (node 194326))) by (vm_compute;reflexivity).
 assert (X194328:flag st 194328=flag st 194325 || flag st 194326).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D194328).
   pose proof (tap_bit _ _ H _ _ _ W194325) as T194325. cbv [id] in T194325. unfold PhysicalGuard.read in T194325.
   pose proof (tap_bit _ _ H _ _ _ W194326) as T194326. cbv [id] in T194326. unfold PhysicalGuard.read in T194326.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T194325,T194326. destruct (flag st 194325),(flag st 194326);reflexivity. }
 assert (W194320:atwidth (L 194320 123 477) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W194324:atwidth (L 194324 102 533) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D194325:drives (L 194325 128 287) 1 (VExprBinOp VBinLOr (node 194320) (node 194324))) by (vm_compute;reflexivity).
 assert (X194325:flag st 194325=flag st 194320 || flag st 194324).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D194325).
   pose proof (tap_bit _ _ H _ _ _ W194320) as T194320. cbv [id] in T194320. unfold PhysicalGuard.read in T194320.
   pose proof (tap_bit _ _ H _ _ _ W194324) as T194324. cbv [id] in T194324. unfold PhysicalGuard.read in T194324.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T194320,T194324. destruct (flag st 194320),(flag st 194324);reflexivity. }
 assert (W194317:atwidth (L 194317 120 202) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W194319:atwidth (L 194319 67 307) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D194320:drives (L 194320 123 477) 1 (VExprBinOp VBinLOr (node 194317) (node 194319))) by (vm_compute;reflexivity).
 assert (X194320:flag st 194320=flag st 194317 || flag st 194319).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D194320).
   pose proof (tap_bit _ _ H _ _ _ W194317) as T194317. cbv [id] in T194317. unfold PhysicalGuard.read in T194317.
   pose proof (tap_bit _ _ H _ _ _ W194319) as T194319. cbv [id] in T194319. unfold PhysicalGuard.read in T194319.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T194317,T194319. destruct (flag st 194317),(flag st 194319);reflexivity. }
 assert (W194313:atwidth (L 194313 117 452) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W194315:atwidth (L 194315 67 179) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D194317:drives (L 194317 120 202) 1 (VExprBinOp VBinLOr (node 194313) (node 194315))) by (vm_compute;reflexivity).
 assert (X194317:flag st 194317=flag st 194313 || flag st 194315).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D194317).
   pose proof (tap_bit _ _ H _ _ _ W194313) as T194313. cbv [id] in T194313. unfold PhysicalGuard.read in T194313.
   pose proof (tap_bit _ _ H _ _ _ W194315) as T194315. cbv [id] in T194315. unfold PhysicalGuard.read in T194315.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T194313,T194315. destruct (flag st 194313),(flag st 194315);reflexivity. }
 assert (W268490:atwidth (L 268490 871 1227) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W194314:atwidth (L 194314 16 259) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D194315:drives (L 194315 67 179) 1 (VExprBinOp VBinLAnd (node 268490) (node 194314))) by (vm_compute;reflexivity).
 assert (X194315:flag st 194315=flag st 268490 && flag st 194314).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D194315).
   pose proof (tap_bit _ _ H _ _ _ W268490) as T268490. cbv [id] in T268490. unfold PhysicalGuard.read in T268490.
   pose proof (tap_bit _ _ H _ _ _ W194314) as T194314. cbv [id] in T194314. unfold PhysicalGuard.read in T194314.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T268490,T194314. destruct (flag st 268490),(flag st 194314);reflexivity. }
 assert (W268489:atwidth (L 268489 871 1226) 4) by (vm_compute;repeat constructor;discriminate).
 assert (D194314:drives (L 194314 16 259) 1 (VExprBinOp VBinEq (node 268489) (RV.lit 4 0))) by (vm_compute;reflexivity).
 assert (X194314:flag st 194314=(word st 268489=?0)).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D194314).
   destruct (PhysicalPc.get _ _ H _ _ _ _ W268489) as [Q T]. cbv [id] in Q,T. unfold rd in T.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T. change (0<=word st 268489<16) in Q. remember (word st 268489) as q. assert (q=0 \/ q=1 \/ q=2 \/ q=3 \/ q=4 \/ q=5 \/ q=6 \/ q=7 \/ q=8 \/ q=9 \/ q=10 \/ q=11 \/ q=12 \/ q=13 \/ q=14 \/ q=15) as [->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]]]]]]] by lia; reflexivity. }
 assert (W196247:atwidth (L 196247 16 448) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W194318:atwidth (L 194318 16 261) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D194319:drives (L 194319 67 307) 1 (VExprBinOp VBinLAnd (node 196247) (node 194318))) by (vm_compute;reflexivity).
 assert (X194319:flag st 194319=flag st 196247 && flag st 194318).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D194319).
   pose proof (tap_bit _ _ H _ _ _ W196247) as T196247. cbv [id] in T196247. unfold PhysicalGuard.read in T196247.
   pose proof (tap_bit _ _ H _ _ _ W194318) as T194318. cbv [id] in T194318. unfold PhysicalGuard.read in T194318.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T196247,T194318. destruct (flag st 196247),(flag st 194318);reflexivity. }
 assert (W268608:atwidth (L 268608 871 1345) 4) by (vm_compute;repeat constructor;discriminate).
 assert (D194318:drives (L 194318 16 261) 1 (VExprBinOp VBinEq (node 268608) (RV.lit 4 0))) by (vm_compute;reflexivity).
 assert (X194318:flag st 194318=(word st 268608=?0)).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D194318).
   destruct (PhysicalPc.get _ _ H _ _ _ _ W268608) as [Q T]. cbv [id] in Q,T. unfold rd in T.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T. change (0<=word st 268608<16) in Q. remember (word st 268608) as q. assert (q=0 \/ q=1 \/ q=2 \/ q=3 \/ q=4 \/ q=5 \/ q=6 \/ q=7 \/ q=8 \/ q=9 \/ q=10 \/ q=11 \/ q=12 \/ q=13 \/ q=14 \/ q=15) as [->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]]]]]]] by lia; reflexivity. }
 assert (W194940:atwidth (L 194940 67 273) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D194941:drives (L 194941 102 628) 1 (VExprBinOp VBinLAnd (node 196247) (node 194940))) by (vm_compute;reflexivity).
 assert (X194941:flag st 194941=flag st 196247 && flag st 194940).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D194941).
   pose proof (tap_bit _ _ H _ _ _ W196247) as T196247. cbv [id] in T196247. unfold PhysicalGuard.read in T196247.
   pose proof (tap_bit _ _ H _ _ _ W194940) as T194940. cbv [id] in T194940. unfold PhysicalGuard.read in T194940.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T196247,T194940. destruct (flag st 196247),(flag st 194940);reflexivity. }
 assert (W268598:atwidth (L 268598 871 1335) 4) by (vm_compute;repeat constructor;discriminate).
 assert (D196247:drives (L 196247 16 448) 1 (VExprUniOp VUniOr (node 268598))) by (vm_compute;reflexivity).
 assert (X196247:flag st 196247=negb (word st 268598=?0)).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D196247).
   destruct (PhysicalPc.get _ _ H _ _ _ _ W268598) as [Q T]. cbv [id] in Q,T. unfold rd in T.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T. change (0<=word st 268598<16) in Q. remember (word st 268598) as q. assert (q=0 \/ q=1 \/ q=2 \/ q=3 \/ q=4 \/ q=5 \/ q=6 \/ q=7 \/ q=8 \/ q=9 \/ q=10 \/ q=11 \/ q=12 \/ q=13 \/ q=14 \/ q=15) as [->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]]]]]]] by lia; reflexivity. }
 rewrite X194619,X194335,X194334,X194333,X194328,X194325,X194320,X194317,X194315,X194314,X194319,X194318,X194941,X196247.
 clear - st. intros P A B. apply andb_prop in P as [_ P]. apply andb_prop in P as [P _].
 apply andb_prop in P as [_ P]. apply negb_true_iff in P.
 apply orb_false_iff in P as [P _]. apply orb_false_iff in P as [P _].
 apply orb_false_iff in P as [P R]. apply orb_false_iff in P as [_ P].
 split.
 - destruct (flag st 268490);[rewrite (A eq_refl),Z.eqb_refl in P;discriminate|reflexivity].
 - destruct (word st 268598=?0) eqn:E;[reflexivity|].
   rewrite (B (proj1 (Z.eqb_neq _ _) E)),Z.eqb_refl in R. discriminate.
Qed.
End PipelineLoadHeldMmBusPriority.
