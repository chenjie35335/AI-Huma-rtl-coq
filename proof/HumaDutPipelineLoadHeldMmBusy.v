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

Module PipelineLoadHeldMmBusy.
Lemma selected init env s p:DutTrace.legal init env s p ->
 flag (fst(s p)) 280529=true -> flag (fst(s p)) 194016=true \/ flag (fst(s p)) 271544=true.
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
 destruct (flag st 194016);[intro;left;reflexivity|]. intro B. right.
 destruct (flag st 194014);[exact B|]. destruct (flag st 194021);[exact B|]. destruct (flag st 194023);[discriminate B|exact B].
Qed.
End PipelineLoadHeldMmBusy.
