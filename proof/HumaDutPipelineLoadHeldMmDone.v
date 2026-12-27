From Huma Require Import HumaDutStore.
Import NativeStore.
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

Module PipelineLoadHeldMmDone.
Lemma selected init env s p:DutTrace.legal init env s p ->
 flag (fst(s p)) 280530=true -> flag (fst(s p)) 194014=false -> flag (fst(s p)) 194023=true.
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
 destruct (flag st 194016);[discriminate|]. destruct (flag st 194014);[intros _ X;discriminate|].
 destruct (flag st 194021);[discriminate|]. destruct (flag st 194023);[intros;reflexivity|discriminate].
Qed.
End PipelineLoadHeldMmDone.
