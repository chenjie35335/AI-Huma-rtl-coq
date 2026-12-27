From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutPc
 HumaDutStateNextRefine HumaDutStateNextOverwrite HumaDutStateNextCollision
 HumaDutArb HumaDutArbWriter HumaDutArbHistory HumaDutArbResults HumaDutArbReplay HumaDutPrfWriter.
From Huma Require Import HumaDutStateNextTimeline HumaDutStateNextVisible
 HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutWbRobOrigin HumaDutWbRobRetained
 HumaDutRobDonePhysical HumaDutRobDoneCursor HumaDutRobDonePort HumaDutMatchDispatch.
From Huma Require Import HumaDutStateNextOwner HumaDutStateNextProducer HumaDutWbRobEdge
  HumaDutWbRobAlloc HumaDutWbRobTagTrace HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutStateNextLocal HumaDutStateNextAge HumaDutStateNextInvariant
 HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite
 HumaDutWbRobEnqueue HumaDutWbRobOwned HumaDutWbRobDispatch HumaDutWbRobGeneration
 HumaDutWbRobHistory HumaDutWbRobOrdinary HumaDutRobDoneEnqueue HumaDutRobDoneRetention
 HumaDutRobDoneAllocation HumaDutRobDoneSurvivor HumaDutRobDoneHistory.
From Huma Require Import HumaDutWbRobMask HumaDutGprOrigin HumaDutGprOriginCert
 HumaDutGprOriginMatch HumaDutMatchDecode HumaDutTrapLogic HumaDutReadRoute.
From Huma Require Import HumaDutGprPermitTree.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchReplay HumaDutGprPermitEval
 HumaDutMatchPath HumaDutMatchMux HumaDutGprCommit HumaDutWb.
From Huma Require Import HumaDutGprPermitFlow HumaDutGprPermitPins HumaDutGprPermit
 HumaDutMatchRoutes HumaDutGprOriginLink HumaDutReclaim HumaDutArbKill HumaDutCsrIrq.
Import GprPermitTree GprPermitFast GprPermitEval.
From Huma Require Import HumaDutGprPositiveMask.
From Huma Require Import HumaDutGprPositivePins.
From Huma Require Import HumaDutGprPositiveBit.
From Huma Require Import HumaDutGprPositiveOp.
From Huma Require Import HumaDutGprPositiveFields.
From Huma Require Import HumaDutGprPositiveFlow HumaDutStqFastTypeFault.
From Huma Require Import HumaDutGprPositiveReplay HumaDutGprAddr HumaDutRdPlan HumaDutRdLookup
 HumaDutRdDecode HumaDutNoWrite HumaDutUpper HumaDutResultRd HumaDutLoadDecode HumaDutUValue.
From Huma Require Import HumaDutGprPositiveLookup HumaDutGprOriginCommit HumaDutFetchLine
 HumaDutExLoadReplay HumaDutChecker HumaDutCapture0.
From Huma Require Import HumaDutGprPositiveAddress HumaDutStqFastTypePf HumaDutCsrEvent HumaDutGprSplit
 HumaDutGprData HumaDutGprTrace HumaDutRobMask.
From Huma Require Import HumaDutGprPositive HumaDutStqFastTypeRetire HumaDutLdEnable
 HumaDutLdStep HumaDutRdStep HumaDutExDivRoute HumaDutWbRobExplain HumaDutWbRobExecution
 HumaDutWbRobTransition HumaDutWbRobLoadFire HumaDutWbRobFall HumaDutWbRobNonzero
 HumaDutWbRobExclusive HumaDutWbRobPacket HumaDutWbRobCommit HumaDutWbRob
 HumaDutArbIssue HumaDutArbExec HumaDutArbInteger HumaDutArbProducer HumaDutArbKill.
From Huma Require Import HumaDutStq HumaDutStqUpdate HumaDutStqWrite HumaDutRobDoneTally HumaDutRobDoneOffers HumaDutRobDoneSend HumaDutRobDoneHead.
From Huma Require Import HumaDutGprIqCount HumaDutGprIqCompare HumaDutGprIqSelect HumaDutGprOpIqRoute
 HumaDutGprIqOneHot HumaDutGprIqHistory HumaDutGprIqLayout HumaDutGprIqStage HumaDutGprIqOrder
 HumaDutGprIqExclusive HumaDutGprIqActive HumaDutGprIqRequest HumaDutGprIqDispatch HumaDutGprIqGrant.
From Huma Require Import HumaDutCsrPathRowReady HumaDutMatchFtqLogic.
Module CsrPathRowRead.
Import ReadZero MatchTree MatchExtract MatchFtqBus CsrPathRowReady.
Definition ps:=[21;22;117]%nat.
Definition leaf a b c:=Field 1 (GprIqLayout.full (L a b c) 1).
Definition left:=
(Cat (Cat (Cat (Cat (Cat (Cat (leaf 22016 117 761) (leaf 21941 117 760)) (Cat (leaf 21868 117 759) (leaf 21794 117 758))) (Cat (Cat (leaf 21719 117 757) (leaf 21644 117 756)) (Cat (leaf 21570 117 755) (leaf 21496 117 754)))) (Cat (Cat (Cat (leaf 21421 117 753) (leaf 21346 117 752)) (Cat (leaf 21271 117 751) (leaf 21195 117 750))) (Cat (Cat (leaf 21118 117 749) (leaf 21043 117 748)) (Cat (leaf 20967 117 747) (leaf 20890 117 746))))) 
(Cat (Cat (Cat (Cat (leaf 20815 117 745) (leaf 20741 117 744)) (Cat (leaf 20667 117 743) (leaf 20593 117 742))) (Cat (Cat (leaf 20520 117 741) (leaf 20446 117 740)) (Cat (leaf 20373 117 739) (leaf 20298 117 738)))) (Cat (Cat (Cat (leaf 20222 117 737) (leaf 20149 117 736)) (Cat (leaf 20075 117 735) (leaf 20001 117 734))) (Cat (Cat (leaf 19926 117 733) (leaf 19852 117 732)) (Cat (leaf 19778 117 731) (leaf 19703 117 730)))))) 
(Cat (Cat (Cat (Cat (Cat (leaf 19630 117 729) (leaf 19556 117 728)) (Cat (leaf 19481 117 727) (leaf 19405 117 726))) (Cat (Cat (leaf 19332 117 725) (leaf 19256 117 724)) (Cat (leaf 19180 117 723) (leaf 19103 117 722)))) (Cat (Cat (Cat (leaf 19028 117 721) (leaf 18953 117 720)) (Cat (leaf 18876 117 719) (leaf 18801 117 718))) (Cat (Cat (leaf 18727 117 717) (leaf 18652 117 716)) (Cat (leaf 18578 117 715) (leaf 18503 117 714))))) 
(Cat (Cat (Cat (Cat (leaf 18430 117 713) (leaf 18356 117 712)) (Cat (leaf 18282 117 711) (leaf 18209 117 710))) (Cat (Cat (leaf 18135 117 709) (leaf 18062 117 708)) (Cat (leaf 17987 117 707) (leaf 17912 117 706)))) (Cat (Cat (Cat (leaf 17839 117 705) (leaf 17764 117 704)) (Cat (leaf 17690 117 703) (leaf 17616 117 702))) (Cat (Cat (leaf 17542 117 701) (leaf 17468 117 700)) (Cat (leaf 17393 117 699) (leaf 17320 117 698))))))).
Definition r0bus:=
(Cat (Cat (Cat (Cat (Cat (Cat (leaf 15891 22 231) (leaf 15890 22 224)) (Cat (leaf 15889 22 217) (leaf 15887 22 210))) (Cat (Cat (leaf 15886 22 203) (leaf 15885 22 196)) (Cat (leaf 15884 22 189) (leaf 15883 22 182)))) (Cat (Cat (Cat (leaf 15882 22 175) (leaf 15881 22 168)) (Cat (leaf 15880 22 161) (leaf 15879 22 154))) (Cat (Cat (leaf 15878 22 147) (leaf 15876 22 140)) (Cat (leaf 15875 22 133) (leaf 15874 22 126))))) 
(Cat (Cat (Cat (Cat (leaf 15873 22 119) (leaf 15872 22 112)) (Cat (leaf 15871 22 105) (leaf 15870 22 98))) (Cat (Cat (leaf 15869 22 91) (leaf 15868 22 84)) (Cat (leaf 15867 22 77) (leaf 15865 22 70)))) (Cat (Cat (Cat (leaf 15864 22 63) (leaf 15863 22 56)) (Cat (leaf 15862 22 49) (leaf 15861 22 42))) (Cat (Cat (leaf 15860 22 35) (leaf 15859 22 28)) (Cat (leaf 15858 22 21) (leaf 15857 22 14)))))) 
(Cat (Cat (Cat (Cat (Cat (leaf 15856 22 7) (leaf 15854 22 0)) (Cat (leaf 15853 21 288) (leaf 15852 21 281))) (Cat (Cat (leaf 15851 21 274) (leaf 15850 21 267)) (Cat (leaf 15849 21 260) (leaf 15848 21 253)))) (Cat (Cat (Cat (leaf 15847 21 246) (leaf 15846 21 239)) (Cat (leaf 15845 21 232) (leaf 15843 21 225))) (Cat (Cat (leaf 15842 21 218) (leaf 15841 21 211)) (Cat (leaf 15840 21 204) (leaf 15839 21 197))))) 
(Cat (Cat (Cat (Cat (leaf 15838 21 190) (leaf 15837 21 183)) (Cat (leaf 15836 21 176) (leaf 15835 21 169))) (Cat (Cat (leaf 15834 21 162) (leaf 15832 21 155)) (Cat (leaf 15831 21 148) (leaf 15830 21 141)))) (Cat (Cat (Cat (leaf 15829 21 134) (leaf 15828 21 127)) (Cat (leaf 15827 21 120) (leaf 15826 21 113))) (Cat (Cat (leaf 15825 21 106) (leaf 15824 21 99)) (Cat (leaf 15823 21 92) (leaf 15821 21 85))))))).
Definition r1bus:=
(Cat (Cat (Cat (Cat (Cat (Cat (leaf 16063 22 233) (leaf 16062 22 226)) (Cat (leaf 16061 22 219) (leaf 16060 22 212))) (Cat (Cat (leaf 16059 22 205) (leaf 16058 22 198)) (Cat (leaf 16057 22 191) (leaf 16056 22 184)))) (Cat (Cat (Cat (leaf 16055 22 177) (leaf 16054 22 170)) (Cat (leaf 16052 22 163) (leaf 16051 22 156))) (Cat (Cat (leaf 16050 22 149) (leaf 16049 22 142)) (Cat (leaf 16048 22 135) (leaf 16047 22 128))))) 
(Cat (Cat (Cat (Cat (leaf 16046 22 121) (leaf 16045 22 114)) (Cat (leaf 16044 22 107) (leaf 16043 22 100))) (Cat (Cat (leaf 16041 22 93) (leaf 16040 22 86)) (Cat (leaf 16039 22 79) (leaf 16038 22 72)))) (Cat (Cat (Cat (leaf 16037 22 65) (leaf 16036 22 58)) (Cat (leaf 16035 22 51) (leaf 16034 22 44))) (Cat (Cat (leaf 16033 22 37) (leaf 16032 22 30)) (Cat (leaf 16030 22 23) (leaf 16029 22 16)))))) 
(Cat (Cat (Cat (Cat (Cat (leaf 16028 22 9) (leaf 16027 22 2)) (Cat (leaf 16026 21 290) (leaf 16025 21 283))) (Cat (Cat (leaf 16024 21 276) (leaf 16023 21 269)) (Cat (leaf 16022 21 262) (leaf 16021 21 255)))) (Cat (Cat (Cat (leaf 16019 21 248) (leaf 16018 21 241)) (Cat (leaf 16017 21 234) (leaf 16016 21 227))) (Cat (Cat (leaf 16015 21 220) (leaf 16014 21 213)) (Cat (leaf 16013 21 206) (leaf 16012 21 199))))) 
(Cat (Cat (Cat (Cat (leaf 16011 21 192) (leaf 16010 21 185)) (Cat (leaf 16008 21 178) (leaf 16007 21 171))) (Cat (Cat (leaf 16006 21 164) (leaf 16005 21 157)) (Cat (leaf 16004 21 150) (leaf 16003 21 143)))) (Cat (Cat (Cat (leaf 16002 21 136) (leaf 16001 21 129)) (Cat (leaf 16000 21 122) (leaf 15999 21 115))) (Cat (Cat (leaf 15997 21 108) (leaf 15996 21 101)) (Cat (leaf 15995 21 94) (leaf 15994 21 87))))))).
Definition r2bus:=
(Cat (Cat (Cat (Cat (Cat (Cat (leaf 15985 22 232) (leaf 15983 22 225)) (Cat (leaf 15982 22 218) (leaf 15981 22 211))) (Cat (Cat (leaf 15980 22 204) (leaf 15979 22 197)) (Cat (leaf 15978 22 190) (leaf 15977 22 183)))) (Cat (Cat (Cat (leaf 15976 22 176) (leaf 15975 22 169)) (Cat (leaf 15974 22 162) (leaf 15972 22 155))) (Cat (Cat (leaf 15971 22 148) (leaf 15970 22 141)) (Cat (leaf 15969 22 134) (leaf 15968 22 127))))) 
(Cat (Cat (Cat (Cat (leaf 15967 22 120) (leaf 15966 22 113)) (Cat (leaf 15965 22 106) (leaf 15964 22 99))) (Cat (Cat (leaf 15963 22 92) (leaf 15961 22 85)) (Cat (leaf 15960 22 78) (leaf 15959 22 71)))) (Cat (Cat (Cat (leaf 15958 22 64) (leaf 15957 22 57)) (Cat (leaf 15956 22 50) (leaf 15955 22 43))) (Cat (Cat (leaf 15954 22 36) (leaf 15953 22 29)) (Cat (leaf 15952 22 22) (leaf 15950 22 15)))))) 
(Cat (Cat (Cat (Cat (Cat (leaf 15949 22 8) (leaf 15948 22 1)) (Cat (leaf 15947 21 289) (leaf 15946 21 282))) (Cat (Cat (leaf 15945 21 275) (leaf 15944 21 268)) (Cat (leaf 15943 21 261) (leaf 15942 21 254)))) (Cat (Cat (Cat (leaf 15941 21 247) (leaf 15939 21 240)) (Cat (leaf 15938 21 233) (leaf 15937 21 226))) (Cat (Cat (leaf 15936 21 219) (leaf 15935 21 212)) (Cat (leaf 15934 21 205) (leaf 15933 21 198))))) 
(Cat (Cat (Cat (Cat (leaf 15932 21 191) (leaf 15931 21 184)) (Cat (leaf 15930 21 177) (leaf 15928 21 170))) (Cat (Cat (leaf 15927 21 163) (leaf 15926 21 156)) (Cat (leaf 15925 21 149) (leaf 15924 21 142)))) (Cat (Cat (Cat (leaf 15923 21 135) (leaf 15922 21 128)) (Cat (leaf 15921 21 121) (leaf 15920 21 114))) (Cat (Cat (leaf 15919 21 107) (leaf 15917 21 100)) (Cat (leaf 15916 21 93) (leaf 15915 21 86))))))).
Definition r3bus:=
(Cat (Cat (Cat (Cat (Cat (Cat (leaf 16159 22 234) (leaf 16157 22 227)) (Cat (leaf 16156 22 220) (leaf 16155 22 213))) (Cat (Cat (leaf 16154 22 206) (leaf 16153 22 199)) (Cat (leaf 16152 22 192) (leaf 16151 22 185)))) (Cat (Cat (Cat (leaf 16149 22 178) (leaf 16148 22 171)) (Cat (leaf 16147 22 164) (leaf 16146 22 157))) (Cat (Cat (leaf 16145 22 150) (leaf 16144 22 143)) (Cat (leaf 16143 22 136) (leaf 16142 22 129))))) 
(Cat (Cat (Cat (Cat (leaf 16141 22 122) (leaf 16140 22 115)) (Cat (leaf 16137 22 108) (leaf 16136 22 101))) (Cat (Cat (leaf 16135 22 94) (leaf 16134 22 87)) (Cat (leaf 16133 22 80) (leaf 16132 22 73)))) (Cat (Cat (Cat (leaf 16131 22 66) (leaf 16130 22 59)) (Cat (leaf 16129 22 52) (leaf 16128 22 45))) (Cat (Cat (leaf 16126 22 38) (leaf 16125 22 31)) (Cat (leaf 16124 22 24) (leaf 16123 22 17)))))) 
(Cat (Cat (Cat (Cat (Cat (leaf 16122 22 10) (leaf 16121 22 3)) (Cat (leaf 16120 21 291) (leaf 16119 21 284))) (Cat (Cat (leaf 16118 21 277) (leaf 16117 21 270)) (Cat (leaf 16115 21 263) (leaf 16114 21 256)))) (Cat (Cat (Cat (leaf 16113 21 249) (leaf 16112 21 242)) (Cat (leaf 16111 21 235) (leaf 16110 21 228))) (Cat (Cat (leaf 16109 21 221) (leaf 16108 21 214)) (Cat (leaf 16107 21 207) (leaf 16106 21 200))))) 
(Cat (Cat (Cat (Cat (leaf 16104 21 193) (leaf 16103 21 186)) (Cat (leaf 16102 21 179) (leaf 16100 21 172))) (Cat (Cat (leaf 16099 21 165) (leaf 16098 21 158)) (Cat (leaf 16097 21 151) (leaf 16096 21 144)))) (Cat (Cat (Cat (leaf 16095 21 137) (leaf 16094 21 130)) (Cat (leaf 16092 21 123) (leaf 16091 21 116))) (Cat (Cat (leaf 16090 21 109) (leaf 16089 21 102)) (Cat (leaf 16088 21 95) (leaf 16087 21 88))))))).
Definition right l:=nth l [r0bus;r1bus;r2bus;r1bus;r3bus;r3bus] r0bus.
Definition ingress l:=nth l [(L 15892 120 441);(L 16064 121 0);(L 15986 120 442);(L 16064 121 0);(L 16160 121 1);(L 16160 121 1)] z.
Definition mask l:=nth l [(L 26929 0 269);(L 15908 156 1001);(L 15987 190 533);(L 16066 218 224);(L 16079 267 572);(L 16161 278 609)] z.
Lemma proper : let f:=pages ps in ok f left && forallb (fun l=>ok f (right l)) (seq 0 6)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma at_bit i : (i<64)%nat ->
 seek left (Z.of_nat i) 1=Some (id (ready (at_row i)),0).
Proof.
 assert (A:forallb (fun i=> match seek left (Z.of_nat i) 1 with
 | Some (k,o)=> (k=?id (ready (at_row i)))&&(o=?0)|None=>false end) (seq 0 64)=true)
   by (vm_compute;reflexivity).
 intro I. rewrite forallb_forall in A. specialize (A i (proj2 (in_seq 64 0 i) ltac:(lia))).
 destruct (seek _ _ _) as [[k o]|];[|discriminate]. rewrite andb_true_iff,!Z.eqb_eq in A. destruct A as [-> ->]. reflexivity.
Qed.
Lemma row_mask l : (l<6)%nat -> atwidth (mask l) 64 /\
 drives (GprIqOneHot.source l) 64 (VExprBinOp VBinBAnd (op (ingress l)) (op (mask l))) /\
 drives (ingress l) 64 (VExprBinOp VBinBAnd (expr left) (expr (right l))).
Proof. intro J. do 6 (destruct l;[vm_compute;repeat split|]);lia. Qed.
Theorem current d st l i : observed d st -> (l<6)%nat -> (i<64)%nat ->
 pick st 1 (GprIqLayout.take l i)=1 -> live st i=true.
Proof.
 intros H J I T. apply Z.eqb_eq in T.
 
 change ((bitSlice (word st (id (GprIqOneHot.out l))) (Z.of_nat i) (Z.of_nat i+1)=?1)=true) in T.
 rewrite Reclaim.extract,(GprIqOneHot.data _ _ _ H J),Z.land_spec in T by lia.
 apply andb_true_iff in T as [T _].
 destruct (proj1 (andb_true_iff _ _) proper) as [X Y].
 pose proof (checked _ _ X) as A. pose proof (checked _ _ (proj1 (forallb_forall _ _) Y l (proj2 (in_seq 6 0 l) ltac:(lia)))) as B.
 destruct (row_mask l J) as [P [V D]].
 pose proof (evaluate _ _ _ H B) as E1.
 assert (W1:width_of_tree (right l)=64) by (do 6 (destruct l;[reflexivity|]);lia).
 rewrite W1 in E1.
 pose proof (wiring _ _ H _ _ _ _ _ _ D ltac:(lia)
   (clear_bits d st 64 ltac:(lia) _ _ _ _ (evaluate _ _ _ H A) E1)) as E.

 pose proof (wiring _ _ H _ _ _ _ _ _ V ltac:(lia)
    (clear_bits d st 64 ltac:(lia) _ (op (mask l)) _ _ E (PhysicalPc.get _ _ H _ _ _ _ P))) as R.
 rewrite (same _ _ _ _ _ R),!Z.land_spec in T.
 apply andb_true_iff in T as [T _]. apply andb_true_iff in T as [T _].
 pose proof (proj1 (forallb_forall _ _) cert _ (@nth_In _ i rows (Row z z z z z z z) I)) as U.
 change (check (WbRobMask.cache CsrPathRowReady.ps) (at_row i)=true) in U.
 unfold check,stage in U. rewrite !andb_true_iff in U. destruct U as [_ [_ Q]].
 pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ (GprPositiveMask.extract _ _ _ _ Q)))) as W.
 rewrite <- Reclaim.extract in T by lia.
 exact (eligible _ _ i H I (eq_trans (f_equal (fun x=>x=?1)
  (eq_sym (MatchExtract.full d st left (Z.of_nat i) 1 _ H A ltac:(lia) ltac:(lia)
    ltac:(change (Z.of_nat i+1<=64);lia) (at_bit _ I) W))) T)).
Qed.
End CsrPathRowRead.
