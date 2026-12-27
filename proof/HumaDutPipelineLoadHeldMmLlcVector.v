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
From Huma Require Import HumaDutLoadAddress HumaDutPtwNextOneHot HumaDutPipelineLoadHeldMmLlcMux.
Module PipelineLoadHeldMmLlcVector.
Import PipelineLoadHeldMmLlcMux.
Definition vec:=Select.tree 1 (node 196846) (node 196838) (node 196831) (node 196825) (node 196818) (node 196811) (node 196805) (node 196799).
Lemma vector d st (H:observed d st):exists x,
  good d st 8 vec x /\ forall i,(i<8)%nat -> Z.testbit x (Z.of_nat i)=true ->
  flag st (268702+16*Z.of_nat i)=true.
Proof.
 assert (W196846:atwidth (L 196846 16 547) 1) by (vm_compute;repeat constructor;discriminate).
 pose proof (good_tap _ _ H 1 (direct (L 196846 16 547) 1) ltac:(lia) (conj W196846 eq_refl)) as G196846.
 change (good d st 1 (node 196846) (word st 196846)) in G196846.
 assert (W196838:atwidth (L 196838 16 545) 1) by (vm_compute;repeat constructor;discriminate).
 pose proof (good_tap _ _ H 1 (direct (L 196838 16 545) 1) ltac:(lia) (conj W196838 eq_refl)) as G196838.
 change (good d st 1 (node 196838) (word st 196838)) in G196838.
 assert (W196831:atwidth (L 196831 16 543) 1) by (vm_compute;repeat constructor;discriminate).
 pose proof (good_tap _ _ H 1 (direct (L 196831 16 543) 1) ltac:(lia) (conj W196831 eq_refl)) as G196831.
 change (good d st 1 (node 196831) (word st 196831)) in G196831.
 assert (W196825:atwidth (L 196825 16 541) 1) by (vm_compute;repeat constructor;discriminate).
 pose proof (good_tap _ _ H 1 (direct (L 196825 16 541) 1) ltac:(lia) (conj W196825 eq_refl)) as G196825.
 change (good d st 1 (node 196825) (word st 196825)) in G196825.
 assert (W196818:atwidth (L 196818 16 539) 1) by (vm_compute;repeat constructor;discriminate).
 pose proof (good_tap _ _ H 1 (direct (L 196818 16 539) 1) ltac:(lia) (conj W196818 eq_refl)) as G196818.
 change (good d st 1 (node 196818) (word st 196818)) in G196818.
 assert (W196811:atwidth (L 196811 16 537) 1) by (vm_compute;repeat constructor;discriminate).
 pose proof (good_tap _ _ H 1 (direct (L 196811 16 537) 1) ltac:(lia) (conj W196811 eq_refl)) as G196811.
 change (good d st 1 (node 196811) (word st 196811)) in G196811.
 assert (W196805:atwidth (L 196805 16 535) 1) by (vm_compute;repeat constructor;discriminate).
 pose proof (good_tap _ _ H 1 (direct (L 196805 16 535) 1) ltac:(lia) (conj W196805 eq_refl)) as G196805.
 change (good d st 1 (node 196805) (word st 196805)) in G196805.
 assert (W196799:atwidth (L 196799 16 533) 1) by (vm_compute;repeat constructor;discriminate).
 pose proof (good_tap _ _ H 1 (direct (L 196799 16 533) 1) ltac:(lia) (conj W196799 eq_refl)) as G196799.
 change (good d st 1 (node 196799) (word st 196799)) in G196799.
 pose proof (LoadAddress.combine _ _ 1 1 _ _ _ _ ltac:(lia) ltac:(lia) G196846 G196838) as P1_0.
 pose proof (LoadAddress.combine _ _ 1 1 _ _ _ _ ltac:(lia) ltac:(lia) G196831 G196825) as P1_2.
 pose proof (LoadAddress.combine _ _ 1 1 _ _ _ _ ltac:(lia) ltac:(lia) G196818 G196811) as P1_4.
 pose proof (LoadAddress.combine _ _ 1 1 _ _ _ _ ltac:(lia) ltac:(lia) G196805 G196799) as P1_6.
 pose proof (LoadAddress.combine _ _ 2 2 _ _ _ _ ltac:(lia) ltac:(lia) P1_0 P1_2) as P2_0.
 pose proof (LoadAddress.combine _ _ 2 2 _ _ _ _ ltac:(lia) ltac:(lia) P1_4 P1_6) as P2_2.
 pose proof (LoadAddress.combine _ _ 4 4 _ _ _ _ ltac:(lia) ltac:(lia) P2_0 P2_2) as P4_0.
 destruct (Select.packed8 d st 1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ltac:(lia) G196846 G196838 G196831 G196825 G196818 G196811 G196805 G196799) as (_&_&x&V&M).
 assert (G:good d st 8 vec x).
 { destruct P4_0 as [W T]. change (ev d st vec=value 8 x) in V. split;[|exact V].
   pose proof (eq_trans (eq_sym V) T) as E. inversion E;subst;exact W. }
 exists x. split;[exact G|].
 assert (W268814:atwidth (L 268814 872 136) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W268811:atwidth (L 268811 872 133) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D196846:drives (L 196846 16 547) 1 (VExprBinOp VBinLAnd (node 268814) (node 268811))) by (vm_compute;reflexivity).
 assert (X196846:flag st 196846=flag st 268814 && flag st 268811).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D196846).
   pose proof (tap_bit _ _ H _ _ _ W268814) as T268814. cbv [id] in T268814. unfold PhysicalGuard.read in T268814.
   pose proof (tap_bit _ _ H _ _ _ W268811) as T268811. cbv [id] in T268811. unfold PhysicalGuard.read in T268811.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T268814,T268811. destruct (flag st 268814),(flag st 268811);reflexivity. }
 assert (W268798:atwidth (L 268798 872 120) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W268795:atwidth (L 268795 872 117) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D196838:drives (L 196838 16 545) 1 (VExprBinOp VBinLAnd (node 268798) (node 268795))) by (vm_compute;reflexivity).
 assert (X196838:flag st 196838=flag st 268798 && flag st 268795).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D196838).
   pose proof (tap_bit _ _ H _ _ _ W268798) as T268798. cbv [id] in T268798. unfold PhysicalGuard.read in T268798.
   pose proof (tap_bit _ _ H _ _ _ W268795) as T268795. cbv [id] in T268795. unfold PhysicalGuard.read in T268795.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T268798,T268795. destruct (flag st 268798),(flag st 268795);reflexivity. }
 assert (W268782:atwidth (L 268782 872 104) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W268779:atwidth (L 268779 872 101) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D196831:drives (L 196831 16 543) 1 (VExprBinOp VBinLAnd (node 268782) (node 268779))) by (vm_compute;reflexivity).
 assert (X196831:flag st 196831=flag st 268782 && flag st 268779).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D196831).
   pose proof (tap_bit _ _ H _ _ _ W268782) as T268782. cbv [id] in T268782. unfold PhysicalGuard.read in T268782.
   pose proof (tap_bit _ _ H _ _ _ W268779) as T268779. cbv [id] in T268779. unfold PhysicalGuard.read in T268779.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T268782,T268779. destruct (flag st 268782),(flag st 268779);reflexivity. }
 assert (W268766:atwidth (L 268766 872 88) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W268763:atwidth (L 268763 872 85) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D196825:drives (L 196825 16 541) 1 (VExprBinOp VBinLAnd (node 268766) (node 268763))) by (vm_compute;reflexivity).
 assert (X196825:flag st 196825=flag st 268766 && flag st 268763).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D196825).
   pose proof (tap_bit _ _ H _ _ _ W268766) as T268766. cbv [id] in T268766. unfold PhysicalGuard.read in T268766.
   pose proof (tap_bit _ _ H _ _ _ W268763) as T268763. cbv [id] in T268763. unfold PhysicalGuard.read in T268763.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T268766,T268763. destruct (flag st 268766),(flag st 268763);reflexivity. }
 assert (W268750:atwidth (L 268750 872 72) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W268747:atwidth (L 268747 872 69) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D196818:drives (L 196818 16 539) 1 (VExprBinOp VBinLAnd (node 268750) (node 268747))) by (vm_compute;reflexivity).
 assert (X196818:flag st 196818=flag st 268750 && flag st 268747).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D196818).
   pose proof (tap_bit _ _ H _ _ _ W268750) as T268750. cbv [id] in T268750. unfold PhysicalGuard.read in T268750.
   pose proof (tap_bit _ _ H _ _ _ W268747) as T268747. cbv [id] in T268747. unfold PhysicalGuard.read in T268747.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T268750,T268747. destruct (flag st 268750),(flag st 268747);reflexivity. }
 assert (W268734:atwidth (L 268734 872 56) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W268731:atwidth (L 268731 872 53) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D196811:drives (L 196811 16 537) 1 (VExprBinOp VBinLAnd (node 268734) (node 268731))) by (vm_compute;reflexivity).
 assert (X196811:flag st 196811=flag st 268734 && flag st 268731).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D196811).
   pose proof (tap_bit _ _ H _ _ _ W268734) as T268734. cbv [id] in T268734. unfold PhysicalGuard.read in T268734.
   pose proof (tap_bit _ _ H _ _ _ W268731) as T268731. cbv [id] in T268731. unfold PhysicalGuard.read in T268731.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T268734,T268731. destruct (flag st 268734),(flag st 268731);reflexivity. }
 assert (W268718:atwidth (L 268718 872 40) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W268715:atwidth (L 268715 872 37) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D196805:drives (L 196805 16 535) 1 (VExprBinOp VBinLAnd (node 268718) (node 268715))) by (vm_compute;reflexivity).
 assert (X196805:flag st 196805=flag st 268718 && flag st 268715).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D196805).
   pose proof (tap_bit _ _ H _ _ _ W268718) as T268718. cbv [id] in T268718. unfold PhysicalGuard.read in T268718.
   pose proof (tap_bit _ _ H _ _ _ W268715) as T268715. cbv [id] in T268715. unfold PhysicalGuard.read in T268715.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T268718,T268715. destruct (flag st 268718),(flag st 268715);reflexivity. }
 assert (W268702:atwidth (L 268702 872 24) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W268699:atwidth (L 268699 872 21) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D196799:drives (L 196799 16 533) 1 (VExprBinOp VBinLAnd (node 268702) (node 268699))) by (vm_compute;reflexivity).
 assert (X196799:flag st 196799=flag st 268702 && flag st 268699).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D196799).
   pose proof (tap_bit _ _ H _ _ _ W268702) as T268702. cbv [id] in T268702. unfold PhysicalGuard.read in T268702.
   pose proof (tap_bit _ _ H _ _ _ W268699) as T268699. cbv [id] in T268699. unfold PhysicalGuard.read in T268699.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T268702,T268699. destruct (flag st 268702),(flag st 268699);reflexivity. }
 intros i I. destruct i as [|[|[|[|[|[|[|[|i]]]]]]]];try lia.
 - pose proof (proj2 (M 7%nat (word st 196799) eq_refl) 0 ltac:(lia)) as J.
   intro Bad. pose proof (eq_trans (eq_sym J) Bad) as B. pose proof (proj1 G196799) as T. change (0<=word st 196799<2) in T.
   assert (Y:flag st 196799=true).
   { unfold flag. destruct (Z.eq_dec (word st 196799) 0) as [K|K];[rewrite K in B;discriminate|].
     apply Z.eqb_eq;lia. }
   rewrite X196799 in Y. exact (proj1 (andb_prop _ _ Y)).
 - pose proof (proj2 (M 6%nat (word st 196805) eq_refl) 0 ltac:(lia)) as J.
   intro Bad. pose proof (eq_trans (eq_sym J) Bad) as B. pose proof (proj1 G196805) as T. change (0<=word st 196805<2) in T.
   assert (Y:flag st 196805=true).
   { unfold flag. destruct (Z.eq_dec (word st 196805) 0) as [K|K];[rewrite K in B;discriminate|].
     apply Z.eqb_eq;lia. }
   rewrite X196805 in Y. exact (proj1 (andb_prop _ _ Y)).
 - pose proof (proj2 (M 5%nat (word st 196811) eq_refl) 0 ltac:(lia)) as J.
   intro Bad. pose proof (eq_trans (eq_sym J) Bad) as B. pose proof (proj1 G196811) as T. change (0<=word st 196811<2) in T.
   assert (Y:flag st 196811=true).
   { unfold flag. destruct (Z.eq_dec (word st 196811) 0) as [K|K];[rewrite K in B;discriminate|].
     apply Z.eqb_eq;lia. }
   rewrite X196811 in Y. exact (proj1 (andb_prop _ _ Y)).
 - pose proof (proj2 (M 4%nat (word st 196818) eq_refl) 0 ltac:(lia)) as J.
   intro Bad. pose proof (eq_trans (eq_sym J) Bad) as B. pose proof (proj1 G196818) as T. change (0<=word st 196818<2) in T.
   assert (Y:flag st 196818=true).
   { unfold flag. destruct (Z.eq_dec (word st 196818) 0) as [K|K];[rewrite K in B;discriminate|].
     apply Z.eqb_eq;lia. }
   rewrite X196818 in Y. exact (proj1 (andb_prop _ _ Y)).
 - pose proof (proj2 (M 3%nat (word st 196825) eq_refl) 0 ltac:(lia)) as J.
   intro Bad. pose proof (eq_trans (eq_sym J) Bad) as B. pose proof (proj1 G196825) as T. change (0<=word st 196825<2) in T.
   assert (Y:flag st 196825=true).
   { unfold flag. destruct (Z.eq_dec (word st 196825) 0) as [K|K];[rewrite K in B;discriminate|].
     apply Z.eqb_eq;lia. }
   rewrite X196825 in Y. exact (proj1 (andb_prop _ _ Y)).
 - pose proof (proj2 (M 2%nat (word st 196831) eq_refl) 0 ltac:(lia)) as J.
   intro Bad. pose proof (eq_trans (eq_sym J) Bad) as B. pose proof (proj1 G196831) as T. change (0<=word st 196831<2) in T.
   assert (Y:flag st 196831=true).
   { unfold flag. destruct (Z.eq_dec (word st 196831) 0) as [K|K];[rewrite K in B;discriminate|].
     apply Z.eqb_eq;lia. }
   rewrite X196831 in Y. exact (proj1 (andb_prop _ _ Y)).
 - pose proof (proj2 (M 1%nat (word st 196838) eq_refl) 0 ltac:(lia)) as J.
   intro Bad. pose proof (eq_trans (eq_sym J) Bad) as B. pose proof (proj1 G196838) as T. change (0<=word st 196838<2) in T.
   assert (Y:flag st 196838=true).
   { unfold flag. destruct (Z.eq_dec (word st 196838) 0) as [K|K];[rewrite K in B;discriminate|].
     apply Z.eqb_eq;lia. }
   rewrite X196838 in Y. exact (proj1 (andb_prop _ _ Y)).
 - pose proof (proj2 (M 0%nat (word st 196846) eq_refl) 0 ltac:(lia)) as J.
   intro Bad. pose proof (eq_trans (eq_sym J) Bad) as B. pose proof (proj1 G196846) as T. change (0<=word st 196846<2) in T.
   assert (Y:flag st 196846=true).
   { unfold flag. destruct (Z.eq_dec (word st 196846) 0) as [K|K];[rewrite K in B;discriminate|].
     apply Z.eqb_eq;lia. }
   rewrite X196846 in Y. exact (proj1 (andb_prop _ _ Y)).
Qed.
End PipelineLoadHeldMmLlcVector.
