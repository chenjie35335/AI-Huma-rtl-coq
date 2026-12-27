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
From Huma Require Import HumaDutPipelineLoadHeldMmBusy HumaDutPipelineLoadHeldMmDone HumaDutPipelineLoadHeldMmUnc.
Module PipelineLoadHeldMmQuiet.
Lemma stopped init env s p:DutTrace.legal init env s p -> flag (fst(s p)) 280530=true -> flag (fst(s p)) 194016=false /\ (flag (fst(s p)) 194014=false -> flag (fst(s p)) 194021=false /\ flag (fst(s p)) 194023=true).
Proof.
 intros T. destruct (DutInput.at_edge _ _ _ _ T) as [g [H [I J]]]. set (st:=fst(s p)) in *.
 assert (A:forall k w pn n,row_at inputs pn n=Some (RV.Eqn k w false None (RV.resize w (RV.lit 1 0))) ->
    good g st w (node k) (word (env p) k)).
 { intros k w pn n X. destruct (J _ _ _ X) as [z [B Z]].
   change (sfind k (env p)=value w z) in Z. unfold word. rewrite Z. split;[exact B|exact (eq_trans (I _ _ _ X) Z)]. }
 assert (W194014:atwidth (L 194014 640 210) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W194016:atwidth (L 194016 640 211) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W194021:atwidth (L 194021 102 491) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W194023:atwidth (L 194023 67 106) 1) by (vm_compute;repeat constructor;discriminate).
 assert (I367468:row_at inputs 2 595=Some (RV.Eqn 367468 1 false None (RV.resize 1 (RV.lit 1 0)))) by (vm_compute;repeat constructor;discriminate).
 assert (I367469:row_at inputs 2 596=Some (RV.Eqn 367469 1 false None (RV.resize 1 (RV.lit 1 0)))) by (vm_compute;repeat constructor;discriminate).
 assert (I367470:row_at inputs 2 597=Some (RV.Eqn 367470 1 false None (RV.resize 1 (RV.lit 1 0)))) by (vm_compute;repeat constructor;discriminate).
 assert (I367481:row_at inputs 2 608=Some (RV.Eqn 367481 1 false None (RV.resize 1 (RV.lit 1 0)))) by (vm_compute;repeat constructor;discriminate).
 assert (I367482:row_at inputs 2 609=Some (RV.Eqn 367482 1 false None (RV.resize 1 (RV.lit 1 0)))) by (vm_compute;repeat constructor;discriminate).
 assert (I367486:row_at inputs 2 613=Some (RV.Eqn 367486 1 false None (RV.resize 1 (RV.lit 1 0)))) by (vm_compute;repeat constructor;discriminate).
 assert (D280495:drives (L 280495 102 494) 1 (VExprCond (node 194023) (RV.lit 1 1) (RV.lit 1 0))) by (vm_compute;repeat constructor;discriminate).
 pose proof (width_of _ _ _ D280495) as W280495.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 1 0 ltac:(lia) D280495 (tap_bit _ _ H _ _ _ W194023)
  ltac:(split;[lia|reflexivity]) ltac:(split;[lia|reflexivity])) as X280495. cbv [id] in X280495.
 assert (D280496:drives (L 280496 106 517) 1 (VExprCond (node 194021) (node 367468) (node 280495))) by (vm_compute;repeat constructor;discriminate).
 pose proof (width_of _ _ _ D280496) as W280496.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) D280496 (tap_bit _ _ H _ _ _ W194021)
  (A _ _ _ _ I367468) (PhysicalPc.get _ _ H _ _ _ _ W280495)) as X280496. cbv [id] in X280496.
 assert (D280497:drives (L 280497 641 666) 1 (VExprCond (node 194014) (node 367469) (node 280496))) by (vm_compute;repeat constructor;discriminate).
 pose proof (width_of _ _ _ D280497) as W280497.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) D280497 (tap_bit _ _ H _ _ _ W194014)
  (A _ _ _ _ I367469) (PhysicalPc.get _ _ H _ _ _ _ W280496)) as X280497. cbv [id] in X280497.
 assert (D280498:drives (L 280498 642 888) 1 (VExprCond (node 194016) (node 367470) (node 280497))) by (vm_compute;repeat constructor;discriminate).
 pose proof (width_of _ _ _ D280498) as W280498.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) D280498 (tap_bit _ _ H _ _ _ W194016)
  (A _ _ _ _ I367470) (PhysicalPc.get _ _ H _ _ _ _ W280497)) as X280498. cbv [id] in X280498.
 assert (D280513:drives (L 280513 643 807) 1 (VExprCond (node 194021) (RV.lit 1 0) (node 280498))) by (vm_compute;repeat constructor;discriminate).
 pose proof (width_of _ _ _ D280513) as W280513.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 0 _ ltac:(lia) D280513 (tap_bit _ _ H _ _ _ W194021)
  ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ W280498)) as X280513. cbv [id] in X280513.
 assert (D280514:drives (L 280514 648 139) 1 (VExprCond (node 194014) (node 367481) (node 280513))) by (vm_compute;repeat constructor;discriminate).
 pose proof (width_of _ _ _ D280514) as W280514.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) D280514 (tap_bit _ _ H _ _ _ W194014)
  (A _ _ _ _ I367481) (PhysicalPc.get _ _ H _ _ _ _ W280513)) as X280514. cbv [id] in X280514.
 assert (D280515:drives (L 280515 649 216) 1 (VExprCond (node 194016) (node 367482) (node 280514))) by (vm_compute;repeat constructor;discriminate).
 pose proof (width_of _ _ _ D280515) as W280515.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) D280515 (tap_bit _ _ H _ _ _ W194016)
  (A _ _ _ _ I367482) (PhysicalPc.get _ _ H _ _ _ _ W280514)) as X280515. cbv [id] in X280515.
 assert (D280521:drives (L 280521 649 821) 1 (VExprCond (node 194014) (RV.lit 1 1) (node 280515))) by (vm_compute;repeat constructor;discriminate).
 pose proof (width_of _ _ _ D280521) as W280521.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 1 _ ltac:(lia) D280521 (tap_bit _ _ H _ _ _ W194014)
  ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ W280515)) as X280521. cbv [id] in X280521.
 assert (D280522:drives (L 280522 650 1068) 1 (VExprCond (node 194016) (node 367486) (node 280521))) by (vm_compute;repeat constructor;discriminate).
 pose proof (width_of _ _ _ D280522) as W280522.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) D280522 (tap_bit _ _ H _ _ _ W194016)
  (A _ _ _ _ I367486) (PhysicalPc.get _ _ H _ _ _ _ W280521)) as X280522. cbv [id] in X280522.
 assert (D280530:drives (L 280530 743 260) 1 (VExprCond (node 194016) (RV.lit 1 0) (node 280522))) by (vm_compute;repeat constructor;discriminate).
 pose proof (width_of _ _ _ D280530) as W280530.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 0 _ ltac:(lia) D280530 (tap_bit _ _ H _ _ _ W194016)
  ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ W280522)) as X280530. cbv [id] in X280530.
 unfold flag at 1. rewrite X280530,X280522,X280521,X280515,X280514,X280513,X280498,X280497,X280496,X280495.
 destruct (flag st 194016);[discriminate|]. intro X. split;[reflexivity|]. intro Y. rewrite Y in X.
 destruct (flag st 194021);[discriminate X|]. split;[reflexivity|]. destruct (flag st 194023);[reflexivity|discriminate X].
Qed.
Lemma pending init env s p:DutTrace.legal init env s p -> flag (fst(s p)) 280529=true -> flag (fst(s p)) 194016=false -> flag (fst(s p)) 194014=false -> flag (fst(s p)) 194021=false -> flag (fst(s p)) 194023=false.
Proof.
 intros T. destruct (DutInput.at_edge _ _ _ _ T) as [g [H [I J]]]. set (st:=fst(s p)) in *.
 assert (A:forall k w pn n,row_at inputs pn n=Some (RV.Eqn k w false None (RV.resize w (RV.lit 1 0))) ->
    good g st w (node k) (word (env p) k)).
 { intros k w pn n X. destruct (J _ _ _ X) as [z [B Z]].
   change (sfind k (env p)=value w z) in Z. unfold word. rewrite Z. split;[exact B|exact (eq_trans (I _ _ _ X) Z)]. }
 assert (W194014:atwidth (L 194014 640 210) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W194016:atwidth (L 194016 640 211) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W194021:atwidth (L 194021 102 491) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W194023:atwidth (L 194023 67 106) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W271544:atwidth (L 271544 874 292) 1) by (vm_compute;repeat constructor;discriminate).
 assert (I367474:row_at inputs 2 601=Some (RV.Eqn 367474 1 false None (RV.resize 1 (RV.lit 1 0)))) by (vm_compute;repeat constructor;discriminate).
 assert (I367475:row_at inputs 2 602=Some (RV.Eqn 367475 1 false None (RV.resize 1 (RV.lit 1 0)))) by (vm_compute;repeat constructor;discriminate).
 assert (I367476:row_at inputs 2 603=Some (RV.Eqn 367476 1 false None (RV.resize 1 (RV.lit 1 0)))) by (vm_compute;repeat constructor;discriminate).
 assert (I367483:row_at inputs 2 610=Some (RV.Eqn 367483 1 false None (RV.resize 1 (RV.lit 1 0)))) by (vm_compute;repeat constructor;discriminate).
 assert (I367484:row_at inputs 2 611=Some (RV.Eqn 367484 1 false None (RV.resize 1 (RV.lit 1 0)))) by (vm_compute;repeat constructor;discriminate).
 assert (I367488:row_at inputs 2 615=Some (RV.Eqn 367488 1 false None (RV.resize 1 (RV.lit 1 0)))) by (vm_compute;repeat constructor;discriminate).
 assert (D280503:drives (L 280503 102 496) 1 (VExprCond (node 194023) (RV.lit 1 0) (node 271544))) by (vm_compute;repeat constructor;discriminate).
 pose proof (width_of _ _ _ D280503) as W280503.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 0 _ ltac:(lia) D280503 (tap_bit _ _ H _ _ _ W194023)
  ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ W271544)) as X280503. cbv [id] in X280503.
 assert (D280504:drives (L 280504 106 519) 1 (VExprCond (node 194021) (node 367474) (node 280503))) by (vm_compute;repeat constructor;discriminate).
 pose proof (width_of _ _ _ D280504) as W280504.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) D280504 (tap_bit _ _ H _ _ _ W194021)
  (A _ _ _ _ I367474) (PhysicalPc.get _ _ H _ _ _ _ W280503)) as X280504. cbv [id] in X280504.
 assert (D280505:drives (L 280505 641 668) 1 (VExprCond (node 194014) (node 367475) (node 280504))) by (vm_compute;repeat constructor;discriminate).
 pose proof (width_of _ _ _ D280505) as W280505.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) D280505 (tap_bit _ _ H _ _ _ W194014)
  (A _ _ _ _ I367475) (PhysicalPc.get _ _ H _ _ _ _ W280504)) as X280505. cbv [id] in X280505.
 assert (D280506:drives (L 280506 642 890) 1 (VExprCond (node 194016) (node 367476) (node 280505))) by (vm_compute;repeat constructor;discriminate).
 pose proof (width_of _ _ _ D280506) as W280506.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) D280506 (tap_bit _ _ H _ _ _ W194016)
  (A _ _ _ _ I367476) (PhysicalPc.get _ _ H _ _ _ _ W280505)) as X280506. cbv [id] in X280506.
 assert (D280516:drives (L 280516 643 809) 1 (VExprCond (node 194021) (node 271544) (node 280506))) by (vm_compute;repeat constructor;discriminate).
 pose proof (width_of _ _ _ D280516) as W280516.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) D280516 (tap_bit _ _ H _ _ _ W194021)
  (PhysicalPc.get _ _ H _ _ _ _ W271544) (PhysicalPc.get _ _ H _ _ _ _ W280506)) as X280516. cbv [id] in X280516.
 assert (D280517:drives (L 280517 648 141) 1 (VExprCond (node 194014) (node 367483) (node 280516))) by (vm_compute;repeat constructor;discriminate).
 pose proof (width_of _ _ _ D280517) as W280517.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) D280517 (tap_bit _ _ H _ _ _ W194014)
  (A _ _ _ _ I367483) (PhysicalPc.get _ _ H _ _ _ _ W280516)) as X280517. cbv [id] in X280517.
 assert (D280518:drives (L 280518 649 218) 1 (VExprCond (node 194016) (node 367484) (node 280517))) by (vm_compute;repeat constructor;discriminate).
 pose proof (width_of _ _ _ D280518) as W280518.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) D280518 (tap_bit _ _ H _ _ _ W194016)
  (A _ _ _ _ I367484) (PhysicalPc.get _ _ H _ _ _ _ W280517)) as X280518. cbv [id] in X280518.
 assert (D280525:drives (L 280525 649 823) 1 (VExprCond (node 194014) (node 271544) (node 280518))) by (vm_compute;repeat constructor;discriminate).
 pose proof (width_of _ _ _ D280525) as W280525.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) D280525 (tap_bit _ _ H _ _ _ W194014)
  (PhysicalPc.get _ _ H _ _ _ _ W271544) (PhysicalPc.get _ _ H _ _ _ _ W280518)) as X280525. cbv [id] in X280525.
 assert (D280526:drives (L 280526 651 0) 1 (VExprCond (node 194016) (node 367488) (node 280525))) by (vm_compute;repeat constructor;discriminate).
 pose proof (width_of _ _ _ D280526) as W280526.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) D280526 (tap_bit _ _ H _ _ _ W194016)
  (A _ _ _ _ I367488) (PhysicalPc.get _ _ H _ _ _ _ W280525)) as X280526. cbv [id] in X280526.
 assert (D280529:drives (L 280529 743 262) 1 (VExprCond (node 194016) (RV.lit 1 1) (node 280526))) by (vm_compute;repeat constructor;discriminate).
 pose proof (width_of _ _ _ D280529) as W280529.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 1 _ ltac:(lia) D280529 (tap_bit _ _ H _ _ _ W194016)
  ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ W280526)) as X280529. cbv [id] in X280529.
 unfold flag at 1. rewrite X280529,X280526,X280525,X280518,X280517,X280516,X280506,X280505,X280504,X280503.
 intros U A1 B1 C1. rewrite A1,B1,C1 in U. destruct (flag st 194023);[discriminate U|reflexivity].
Qed.
Lemma not_prev d st (H:observed d st):flag st 194016=true -> flag st 271547=false.
Proof.
 assert (A194016:atwidth (L 194012 624 291) 1) by (vm_compute;repeat constructor;discriminate).
 assert (B194016:atwidth (L 194015 16 159) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D194016:drives (L 194016 640 211) 1 (la (node 194012) (node 194015))) by (vm_compute;reflexivity).
 pose proof (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D194016
   (tap_bit _ _ H _ _ _ A194016) (tap_bit _ _ H _ _ _ B194016))) as X194016. cbv [id] in X194016.
 assert (A194012:atwidth (L 194001 67 101) 1) by (vm_compute;repeat constructor;discriminate).
 assert (B194012:atwidth (L 157122 621 1090) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D194012:drives (L 194012 624 291) 1 (la (node 194001) (node 157122))) by (vm_compute;reflexivity).
 pose proof (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D194012
   (tap_bit _ _ H _ _ _ A194012) (tap_bit _ _ H _ _ _ B194012))) as X194012. cbv [id] in X194012.
 assert (A194001:atwidth (L 193999 16 153) 1) by (vm_compute;repeat constructor;discriminate).
 assert (B194001:atwidth (L 194000 16 154) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D194001:drives (L 194001 67 101) 1 (la (node 193999) (node 194000))) by (vm_compute;reflexivity).
 pose proof (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D194001
   (tap_bit _ _ H _ _ _ A194001) (tap_bit _ _ H _ _ _ B194001))) as X194001. cbv [id] in X194001.
 assert (Prev:atwidth (L 271547 874 295) 1) by (vm_compute;repeat constructor;discriminate).
 assert (Inv:flag st 194000=negb (flag st 271547)).
 { apply ReadRoute.bit_value with (d:=d).
   assert (D:drives (L 194000 16 154) 1 (VExprUniOp VUniNot (node 271547))) by (vm_compute;reflexivity).
   apply (compute _ _ H _ _ _ _ _ _ D).
   pose proof (tap_bit _ _ H _ _ _ Prev) as T. cbv [id] in T.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. unfold PhysicalGuard.read in T.
   rewrite T. destruct (flag st 271547);reflexivity. }
 rewrite X194016,X194012,X194001,Inv. destruct (flag st 271547);[rewrite andb_false_r;discriminate|reflexivity].
Qed.
End PipelineLoadHeldMmQuiet.
