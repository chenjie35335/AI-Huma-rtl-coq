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
From Huma Require Import HumaDutMatchFtqLogic HumaDutStore.
Import NativeStore MatchFtqBus.
From Huma Require Import HumaDutPipelineLoadHeldMmLlcBits HumaDutReclaim.
Module PipelineLoadHeldMmLlcMux.
Import PipelineLoadHeldMmLlcBits.
Definition sel st i:=Z.testbit (word st 196934) i.
Definition item st a i:=if sel st i then word st (a+16*i) else 0.
Definition mux st a:=(Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (item st a 0) (item st a 1)) (item st a 2)) (item st a 3)) (item st a 4)) (item st a 5)) (item st a 6)) (item st a 7)).
Lemma master d st (H:observed d st):word st 197709=mux st 268696.
Proof.
 assert (W:atwidth (L 196934 107 100) 8) by (vm_compute;repeat constructor;discriminate).
 assert (D197518:drives (L 197518 113 8) 2 (VExprBinOp VBinBAnd (node 268696) (PipelineLoadHeldMmLlcBits.mask 2 (L 196934 107 100) 0))) by (vm_compute;reflexivity).
 pose proof (gate _ _ H 2 (L 268696 872 18) (L 197518 113 8) (L 196934 107 100) 0 ltac:(lia) D197518
   ltac:(vm_compute;repeat constructor;discriminate) W ltac:(lia)) as E197518.
 cbv [id] in E197518. rewrite Reclaim.extract in E197518 by lia.
 assert (D197541:drives (L 197541 113 15) 2 (VExprBinOp VBinBAnd (node 268712) (PipelineLoadHeldMmLlcBits.mask 2 (L 196934 107 100) 1))) by (vm_compute;reflexivity).
 pose proof (gate _ _ H 2 (L 268712 872 34) (L 197541 113 15) (L 196934 107 100) 1 ltac:(lia) D197541
   ltac:(vm_compute;repeat constructor;discriminate) W ltac:(lia)) as E197541.
 cbv [id] in E197541. rewrite Reclaim.extract in E197541 by lia.
 assert (D197542:drives (L 197542 117 505) 2 (VExprBinOp VBinBOr (node 197518) (node 197541))) by (vm_compute;reflexivity).
 pose proof (combine _ _ H 2 (L 197518 113 8) (L 197541 113 15) (L 197542 117 505) ltac:(lia) D197542
    (width_of _ _ _ D197518) (width_of _ _ _ D197541)) as E197542. cbv [id] in E197542.
 assert (D197567:drives (L 197567 113 22) 2 (VExprBinOp VBinBAnd (node 268728) (PipelineLoadHeldMmLlcBits.mask 2 (L 196934 107 100) 2))) by (vm_compute;reflexivity).
 pose proof (gate _ _ H 2 (L 268728 872 50) (L 197567 113 22) (L 196934 107 100) 2 ltac:(lia) D197567
   ltac:(vm_compute;repeat constructor;discriminate) W ltac:(lia)) as E197567.
 cbv [id] in E197567. rewrite Reclaim.extract in E197567 by lia.
 assert (D197568:drives (L 197568 120 230) 2 (VExprBinOp VBinBOr (node 197542) (node 197567))) by (vm_compute;reflexivity).
 pose proof (combine _ _ H 2 (L 197542 117 505) (L 197567 113 22) (L 197568 120 230) ltac:(lia) D197568
    (width_of _ _ _ D197542) (width_of _ _ _ D197567)) as E197568. cbv [id] in E197568.
 assert (D197596:drives (L 197596 113 29) 2 (VExprBinOp VBinBAnd (node 268744) (PipelineLoadHeldMmLlcBits.mask 2 (L 196934 107 100) 3))) by (vm_compute;reflexivity).
 pose proof (gate _ _ H 2 (L 268744 872 66) (L 197596 113 29) (L 196934 107 100) 3 ltac:(lia) D197596
   ltac:(vm_compute;repeat constructor;discriminate) W ltac:(lia)) as E197596.
 cbv [id] in E197596. rewrite Reclaim.extract in E197596 by lia.
 assert (D197597:drives (L 197597 123 512) 2 (VExprBinOp VBinBOr (node 197568) (node 197596))) by (vm_compute;reflexivity).
 pose proof (combine _ _ H 2 (L 197568 120 230) (L 197596 113 29) (L 197597 123 512) ltac:(lia) D197597
    (width_of _ _ _ D197568) (width_of _ _ _ D197596)) as E197597. cbv [id] in E197597.
 assert (D197624:drives (L 197624 113 36) 2 (VExprBinOp VBinBAnd (node 268760) (PipelineLoadHeldMmLlcBits.mask 2 (L 196934 107 100) 4))) by (vm_compute;reflexivity).
 pose proof (gate _ _ H 2 (L 268760 872 82) (L 197624 113 36) (L 196934 107 100) 4 ltac:(lia) D197624
   ltac:(vm_compute;repeat constructor;discriminate) W ltac:(lia)) as E197624.
 cbv [id] in E197624. rewrite Reclaim.extract in E197624 by lia.
 assert (D197625:drives (L 197625 128 328) 2 (VExprBinOp VBinBOr (node 197597) (node 197624))) by (vm_compute;reflexivity).
 pose proof (combine _ _ H 2 (L 197597 123 512) (L 197624 113 36) (L 197625 128 328) ltac:(lia) D197625
    (width_of _ _ _ D197597) (width_of _ _ _ D197624)) as E197625. cbv [id] in E197625.
 assert (D197652:drives (L 197652 113 43) 2 (VExprBinOp VBinBAnd (node 268776) (PipelineLoadHeldMmLlcBits.mask 2 (L 196934 107 100) 5))) by (vm_compute;reflexivity).
 pose proof (gate _ _ H 2 (L 268776 872 98) (L 197652 113 43) (L 196934 107 100) 5 ltac:(lia) D197652
   ltac:(vm_compute;repeat constructor;discriminate) W ltac:(lia)) as E197652.
 cbv [id] in E197652. rewrite Reclaim.extract in E197652 by lia.
 assert (D197653:drives (L 197653 130 450) 2 (VExprBinOp VBinBOr (node 197625) (node 197652))) by (vm_compute;reflexivity).
 pose proof (combine _ _ H 2 (L 197625 128 328) (L 197652 113 43) (L 197653 130 450) ltac:(lia) D197653
    (width_of _ _ _ D197625) (width_of _ _ _ D197652)) as E197653. cbv [id] in E197653.
 assert (D197679:drives (L 197679 113 50) 2 (VExprBinOp VBinBAnd (node 268792) (PipelineLoadHeldMmLlcBits.mask 2 (L 196934 107 100) 6))) by (vm_compute;reflexivity).
 pose proof (gate _ _ H 2 (L 268792 872 114) (L 197679 113 50) (L 196934 107 100) 6 ltac:(lia) D197679
   ltac:(vm_compute;repeat constructor;discriminate) W ltac:(lia)) as E197679.
 cbv [id] in E197679. rewrite Reclaim.extract in E197679 by lia.
 assert (D197680:drives (L 197680 132 719) 2 (VExprBinOp VBinBOr (node 197653) (node 197679))) by (vm_compute;reflexivity).
 pose proof (combine _ _ H 2 (L 197653 130 450) (L 197679 113 50) (L 197680 132 719) ltac:(lia) D197680
    (width_of _ _ _ D197653) (width_of _ _ _ D197679)) as E197680. cbv [id] in E197680.
 assert (D197708:drives (L 197708 113 57) 2 (VExprBinOp VBinBAnd (node 268808) (PipelineLoadHeldMmLlcBits.mask 2 (L 196934 107 100) 7))) by (vm_compute;reflexivity).
 pose proof (gate _ _ H 2 (L 268808 872 130) (L 197708 113 57) (L 196934 107 100) 7 ltac:(lia) D197708
   ltac:(vm_compute;repeat constructor;discriminate) W ltac:(lia)) as E197708.
 cbv [id] in E197708. rewrite Reclaim.extract in E197708 by lia.
 assert (D197709:drives (L 197709 134 25) 2 (VExprBinOp VBinBOr (node 197680) (node 197708))) by (vm_compute;reflexivity).
 pose proof (combine _ _ H 2 (L 197680 132 719) (L 197708 113 57) (L 197709 134 25) ltac:(lia) D197709
    (width_of _ _ _ D197680) (width_of _ _ _ D197708)) as E197709. cbv [id] in E197709.
 rewrite E197709,E197708,E197680,E197679,E197653,E197652,E197625,E197624,E197597,E197596,E197568,E197567,E197542,E197541,E197518. reflexivity.
Qed.
Lemma tag d st (H:observed d st):word st 197711=mux st 268693.
Proof.
 assert (W:atwidth (L 196934 107 100) 8) by (vm_compute;repeat constructor;discriminate).
 assert (D197519:drives (L 197519 113 9) 4 (VExprBinOp VBinBAnd (node 268693) (PipelineLoadHeldMmLlcBits.mask 4 (L 196934 107 100) 0))) by (vm_compute;reflexivity).
 pose proof (gate _ _ H 4 (L 268693 872 15) (L 197519 113 9) (L 196934 107 100) 0 ltac:(lia) D197519
   ltac:(vm_compute;repeat constructor;discriminate) W ltac:(lia)) as E197519.
 cbv [id] in E197519. rewrite Reclaim.extract in E197519 by lia.
 assert (D197543:drives (L 197543 113 16) 4 (VExprBinOp VBinBAnd (node 268709) (PipelineLoadHeldMmLlcBits.mask 4 (L 196934 107 100) 1))) by (vm_compute;reflexivity).
 pose proof (gate _ _ H 4 (L 268709 872 31) (L 197543 113 16) (L 196934 107 100) 1 ltac:(lia) D197543
   ltac:(vm_compute;repeat constructor;discriminate) W ltac:(lia)) as E197543.
 cbv [id] in E197543. rewrite Reclaim.extract in E197543 by lia.
 assert (D197544:drives (L 197544 117 506) 4 (VExprBinOp VBinBOr (node 197519) (node 197543))) by (vm_compute;reflexivity).
 pose proof (combine _ _ H 4 (L 197519 113 9) (L 197543 113 16) (L 197544 117 506) ltac:(lia) D197544
    (width_of _ _ _ D197519) (width_of _ _ _ D197543)) as E197544. cbv [id] in E197544.
 assert (D197569:drives (L 197569 113 23) 4 (VExprBinOp VBinBAnd (node 268725) (PipelineLoadHeldMmLlcBits.mask 4 (L 196934 107 100) 2))) by (vm_compute;reflexivity).
 pose proof (gate _ _ H 4 (L 268725 872 47) (L 197569 113 23) (L 196934 107 100) 2 ltac:(lia) D197569
   ltac:(vm_compute;repeat constructor;discriminate) W ltac:(lia)) as E197569.
 cbv [id] in E197569. rewrite Reclaim.extract in E197569 by lia.
 assert (D197570:drives (L 197570 120 231) 4 (VExprBinOp VBinBOr (node 197544) (node 197569))) by (vm_compute;reflexivity).
 pose proof (combine _ _ H 4 (L 197544 117 506) (L 197569 113 23) (L 197570 120 231) ltac:(lia) D197570
    (width_of _ _ _ D197544) (width_of _ _ _ D197569)) as E197570. cbv [id] in E197570.
 assert (D197598:drives (L 197598 113 30) 4 (VExprBinOp VBinBAnd (node 268741) (PipelineLoadHeldMmLlcBits.mask 4 (L 196934 107 100) 3))) by (vm_compute;reflexivity).
 pose proof (gate _ _ H 4 (L 268741 872 63) (L 197598 113 30) (L 196934 107 100) 3 ltac:(lia) D197598
   ltac:(vm_compute;repeat constructor;discriminate) W ltac:(lia)) as E197598.
 cbv [id] in E197598. rewrite Reclaim.extract in E197598 by lia.
 assert (D197599:drives (L 197599 123 513) 4 (VExprBinOp VBinBOr (node 197570) (node 197598))) by (vm_compute;reflexivity).
 pose proof (combine _ _ H 4 (L 197570 120 231) (L 197598 113 30) (L 197599 123 513) ltac:(lia) D197599
    (width_of _ _ _ D197570) (width_of _ _ _ D197598)) as E197599. cbv [id] in E197599.
 assert (D197626:drives (L 197626 113 37) 4 (VExprBinOp VBinBAnd (node 268757) (PipelineLoadHeldMmLlcBits.mask 4 (L 196934 107 100) 4))) by (vm_compute;reflexivity).
 pose proof (gate _ _ H 4 (L 268757 872 79) (L 197626 113 37) (L 196934 107 100) 4 ltac:(lia) D197626
   ltac:(vm_compute;repeat constructor;discriminate) W ltac:(lia)) as E197626.
 cbv [id] in E197626. rewrite Reclaim.extract in E197626 by lia.
 assert (D197627:drives (L 197627 128 329) 4 (VExprBinOp VBinBOr (node 197599) (node 197626))) by (vm_compute;reflexivity).
 pose proof (combine _ _ H 4 (L 197599 123 513) (L 197626 113 37) (L 197627 128 329) ltac:(lia) D197627
    (width_of _ _ _ D197599) (width_of _ _ _ D197626)) as E197627. cbv [id] in E197627.
 assert (D197654:drives (L 197654 113 44) 4 (VExprBinOp VBinBAnd (node 268773) (PipelineLoadHeldMmLlcBits.mask 4 (L 196934 107 100) 5))) by (vm_compute;reflexivity).
 pose proof (gate _ _ H 4 (L 268773 872 95) (L 197654 113 44) (L 196934 107 100) 5 ltac:(lia) D197654
   ltac:(vm_compute;repeat constructor;discriminate) W ltac:(lia)) as E197654.
 cbv [id] in E197654. rewrite Reclaim.extract in E197654 by lia.
 assert (D197655:drives (L 197655 130 451) 4 (VExprBinOp VBinBOr (node 197627) (node 197654))) by (vm_compute;reflexivity).
 pose proof (combine _ _ H 4 (L 197627 128 329) (L 197654 113 44) (L 197655 130 451) ltac:(lia) D197655
    (width_of _ _ _ D197627) (width_of _ _ _ D197654)) as E197655. cbv [id] in E197655.
 assert (D197681:drives (L 197681 113 51) 4 (VExprBinOp VBinBAnd (node 268789) (PipelineLoadHeldMmLlcBits.mask 4 (L 196934 107 100) 6))) by (vm_compute;reflexivity).
 pose proof (gate _ _ H 4 (L 268789 872 111) (L 197681 113 51) (L 196934 107 100) 6 ltac:(lia) D197681
   ltac:(vm_compute;repeat constructor;discriminate) W ltac:(lia)) as E197681.
 cbv [id] in E197681. rewrite Reclaim.extract in E197681 by lia.
 assert (D197682:drives (L 197682 132 720) 4 (VExprBinOp VBinBOr (node 197655) (node 197681))) by (vm_compute;reflexivity).
 pose proof (combine _ _ H 4 (L 197655 130 451) (L 197681 113 51) (L 197682 132 720) ltac:(lia) D197682
    (width_of _ _ _ D197655) (width_of _ _ _ D197681)) as E197682. cbv [id] in E197682.
 assert (D197710:drives (L 197710 113 58) 4 (VExprBinOp VBinBAnd (node 268805) (PipelineLoadHeldMmLlcBits.mask 4 (L 196934 107 100) 7))) by (vm_compute;reflexivity).
 pose proof (gate _ _ H 4 (L 268805 872 127) (L 197710 113 58) (L 196934 107 100) 7 ltac:(lia) D197710
   ltac:(vm_compute;repeat constructor;discriminate) W ltac:(lia)) as E197710.
 cbv [id] in E197710. rewrite Reclaim.extract in E197710 by lia.
 assert (D197711:drives (L 197711 134 26) 4 (VExprBinOp VBinBOr (node 197682) (node 197710))) by (vm_compute;reflexivity).
 pose proof (combine _ _ H 4 (L 197682 132 720) (L 197710 113 58) (L 197711 134 26) ltac:(lia) D197711
    (width_of _ _ _ D197682) (width_of _ _ _ D197710)) as E197711. cbv [id] in E197711.
 rewrite E197711,E197710,E197682,E197681,E197655,E197654,E197627,E197626,E197599,E197598,E197570,E197569,E197544,E197543,E197519. reflexivity.
Qed.
Lemma selected d st (H:observed d st):flag st 195886=true -> word st 197709=3.
Proof.
 assert (W197889:atwidth (L 197889 163 174) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W195885:atwidth (L 195885 156 937) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D195886:drives (L 195886 168 195) 1 (VExprBinOp VBinLAnd (node 197889) (node 195885))) by (vm_compute;reflexivity).
 assert (X195886:flag st 195886=flag st 197889 && flag st 195885).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D195886).
   pose proof (tap_bit _ _ H _ _ _ W197889) as T197889. cbv [id] in T197889. unfold PhysicalGuard.read in T197889.
   pose proof (tap_bit _ _ H _ _ _ W195885) as T195885. cbv [id] in T195885. unfold PhysicalGuard.read in T195885.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T197889,T195885. destruct (flag st 197889),(flag st 195885);reflexivity. }
 rewrite X195886. intro E. pose proof (proj2 (andb_prop _ _ E)) as K.
 assert (D:drives (L 195885 156 937) 1 (VExprBinOp VBinEq (node 197709) (RV.lit 2 3))) by (vm_compute;reflexivity).
 assert (W:atwidth (L 197709 134 25) 2) by (vm_compute;repeat constructor;discriminate).
 destruct (PhysicalPc.get _ _ H _ _ _ _ W) as [Q T]. cbv [id] in Q,T. unfold rd in T.
 assert (Y:flag st 195885=(word st 197709=?3)).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D).
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T.
   change (0<=word st 197709<4) in Q. remember (word st 197709) as q.
   assert (q=0 \/ q=1 \/ q=2 \/ q=3) as [->|[->|[->| ->]]] by lia;reflexivity. }
 now apply Z.eqb_eq;rewrite <-Y.
Qed.
End PipelineLoadHeldMmLlcMux.
