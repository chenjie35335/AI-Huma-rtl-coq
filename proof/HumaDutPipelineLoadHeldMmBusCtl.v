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
Module PipelineLoadHeldMmBusCtl.
Definition areg:=R (L 271542 874 290) (L 280528 743 261) (L 280450 744 534) (L 280451 750 21) (L 280461 754 164) (L 367450 2 577).
Lemma checked:ok areg 1.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma selected init env s p:DutTrace.legal init env s p ->
 flag (fst(s p)) 280528=true -> flag (fst(s p)) 194016=false /\ (flag (fst(s p)) 271542=true \/ flag (fst(s p)) 194021=true).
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
 assert (W271542:atwidth (L 271542 874 290) 1) by (vm_compute;repeat constructor;discriminate).
 assert (I367471:row_at inputs 2 598=Some (RV.Eqn 367471 1 false None (RV.resize 1 (RV.lit 1 0)))) by (vm_compute;repeat constructor;discriminate).
 assert (I367472:row_at inputs 2 599=Some (RV.Eqn 367472 1 false None (RV.resize 1 (RV.lit 1 0)))) by (vm_compute;repeat constructor;discriminate).
 assert (I367473:row_at inputs 2 600=Some (RV.Eqn 367473 1 false None (RV.resize 1 (RV.lit 1 0)))) by (vm_compute;repeat constructor;discriminate).
 assert (I367477:row_at inputs 2 604=Some (RV.Eqn 367477 1 false None (RV.resize 1 (RV.lit 1 0)))) by (vm_compute;repeat constructor;discriminate).
 assert (I367478:row_at inputs 2 605=Some (RV.Eqn 367478 1 false None (RV.resize 1 (RV.lit 1 0)))) by (vm_compute;repeat constructor;discriminate).
 assert (I367487:row_at inputs 2 614=Some (RV.Eqn 367487 1 false None (RV.resize 1 (RV.lit 1 0)))) by (vm_compute;repeat constructor;discriminate).
 assert (D280499:drives (L 280499 102 495) 1 (VExprCond (node 194023) (RV.lit 1 0) (node 271542))) by (vm_compute;repeat constructor;discriminate).
 pose proof (width_of _ _ _ D280499) as W280499.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 0 _ ltac:(lia) D280499 (tap_bit _ _ H _ _ _ W194023)
  ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ W271542)) as X280499. cbv [id] in X280499.
 assert (D280500:drives (L 280500 106 518) 1 (VExprCond (node 194021) (node 367471) (node 280499))) by (vm_compute;repeat constructor;discriminate).
 pose proof (width_of _ _ _ D280500) as W280500.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) D280500 (tap_bit _ _ H _ _ _ W194021)
  (A _ _ _ _ I367471) (PhysicalPc.get _ _ H _ _ _ _ W280499)) as X280500. cbv [id] in X280500.
 assert (D280501:drives (L 280501 641 667) 1 (VExprCond (node 194014) (node 367472) (node 280500))) by (vm_compute;repeat constructor;discriminate).
 pose proof (width_of _ _ _ D280501) as W280501.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) D280501 (tap_bit _ _ H _ _ _ W194014)
  (A _ _ _ _ I367472) (PhysicalPc.get _ _ H _ _ _ _ W280500)) as X280501. cbv [id] in X280501.
 assert (D280502:drives (L 280502 642 889) 1 (VExprCond (node 194016) (node 367473) (node 280501))) by (vm_compute;repeat constructor;discriminate).
 pose proof (width_of _ _ _ D280502) as W280502.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) D280502 (tap_bit _ _ H _ _ _ W194016)
  (A _ _ _ _ I367473) (PhysicalPc.get _ _ H _ _ _ _ W280501)) as X280502. cbv [id] in X280502.
 assert (D280507:drives (L 280507 643 808) 1 (VExprCond (node 194021) (RV.lit 1 1) (node 280502))) by (vm_compute;repeat constructor;discriminate).
 pose proof (width_of _ _ _ D280507) as W280507.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 1 _ ltac:(lia) D280507 (tap_bit _ _ H _ _ _ W194021)
  ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ W280502)) as X280507. cbv [id] in X280507.
 assert (D280508:drives (L 280508 648 140) 1 (VExprCond (node 194014) (node 367477) (node 280507))) by (vm_compute;repeat constructor;discriminate).
 pose proof (width_of _ _ _ D280508) as W280508.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) D280508 (tap_bit _ _ H _ _ _ W194014)
  (A _ _ _ _ I367477) (PhysicalPc.get _ _ H _ _ _ _ W280507)) as X280508. cbv [id] in X280508.
 assert (D280509:drives (L 280509 649 217) 1 (VExprCond (node 194016) (node 367478) (node 280508))) by (vm_compute;repeat constructor;discriminate).
 pose proof (width_of _ _ _ D280509) as W280509.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) D280509 (tap_bit _ _ H _ _ _ W194016)
  (A _ _ _ _ I367478) (PhysicalPc.get _ _ H _ _ _ _ W280508)) as X280509. cbv [id] in X280509.
 assert (D280523:drives (L 280523 649 822) 1 (VExprCond (node 194014) (node 271542) (node 280509))) by (vm_compute;repeat constructor;discriminate).
 pose proof (width_of _ _ _ D280523) as W280523.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) D280523 (tap_bit _ _ H _ _ _ W194014)
  (PhysicalPc.get _ _ H _ _ _ _ W271542) (PhysicalPc.get _ _ H _ _ _ _ W280509)) as X280523. cbv [id] in X280523.
 assert (D280524:drives (L 280524 650 1069) 1 (VExprCond (node 194016) (node 367487) (node 280523))) by (vm_compute;repeat constructor;discriminate).
 pose proof (width_of _ _ _ D280524) as W280524.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) D280524 (tap_bit _ _ H _ _ _ W194016)
  (A _ _ _ _ I367487) (PhysicalPc.get _ _ H _ _ _ _ W280523)) as X280524. cbv [id] in X280524.
 assert (D280528:drives (L 280528 743 261) 1 (VExprCond (node 194016) (RV.lit 1 0) (node 280524))) by (vm_compute;repeat constructor;discriminate).
 pose proof (width_of _ _ _ D280528) as W280528.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 0 _ ltac:(lia) D280528 (tap_bit _ _ H _ _ _ W194016)
  ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ W280524)) as X280528. cbv [id] in X280528.
 unfold flag at 1. rewrite X280528,X280524,X280523,X280509,X280508,X280507,X280502,X280501,X280500,X280499.
 destruct (flag st 194016);[discriminate|]. intro B. split;[reflexivity|]. revert B. destruct (flag st 194014);[intro B;left;exact B|].
 destruct (flag st 194021);[intro;right;reflexivity|]. destruct (flag st 194023);[discriminate|intro B;left;exact B].
Qed.
End PipelineLoadHeldMmBusCtl.
