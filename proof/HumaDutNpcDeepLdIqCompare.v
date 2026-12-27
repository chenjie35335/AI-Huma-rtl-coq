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
From Huma Require Import HumaDutStq HumaDutStqUpdate HumaDutStqWrite HumaDutRobDoneTally
 HumaDutNpcDeepLdIqCount HumaDutNpcDeepLdIqTree HumaDutNpcDeepLdIqRoute.
Module NpcDeepLdIqCompare.
Import Stq StqWrite StqUpdate NpcDeepLdIqRank.
Definition cmps:=[[(Pin 224102 123 547);(Pin 224104 134 112);(Pin 224106 134 118);(Pin 224108 134 124);(Pin 224110 134 130);(Pin 224113 134 136);(Pin 224115 134 142);(Pin 224117 134 148)];[(Pin 224136 123 548);(Pin 224138 134 113);(Pin 224141 134 119);(Pin 224143 134 125);(Pin 224145 134 131);(Pin 224147 134 137);(Pin 224149 134 143);(Pin 224151 134 149)];[(Pin 224171 123 549);(Pin 224173 134 114);(Pin 224175 134 120);(Pin 224177 134 126);(Pin 224179 134 132);(Pin 224182 134 138);(Pin 224184 134 144);(Pin 224186 134 150)];[(Pin 224205 123 550);(Pin 224207 134 115);(Pin 224210 134 121);(Pin 224212 134 127);(Pin 224214 134 133);(Pin 224216 134 139);(Pin 224218 134 145);(Pin 224220 134 151)];[(Pin 224239 123 551);(Pin 224241 134 116);(Pin 224243 134 122);(Pin 224245 134 128);(Pin 224247 134 134);(Pin 224249 134 140);(Pin 224251 134 146);(Pin 224253 134 152)];[(Pin 224272 123 552);(Pin 224274 134 117);(Pin 224276 134 123);(Pin 224278 134 129);(Pin 224280 134 135);(Pin 224282 134 141);(Pin 224284 134 147);(Pin 224286 134 153)]].
Definition gates:=[[(Pin 224103 444 31);(Pin 224105 456 890);(Pin 224107 459 71);(Pin 224109 459 131);(Pin 224111 459 191);(Pin 224114 459 251);(Pin 224116 460 24);(Pin 224118 460 84)];[(Pin 224137 444 32);(Pin 224139 456 891);(Pin 224142 459 72);(Pin 224144 459 132);(Pin 224146 459 192);(Pin 224148 459 252);(Pin 224150 460 25);(Pin 224152 460 85)];[(Pin 224172 444 33);(Pin 224174 456 892);(Pin 224176 459 73);(Pin 224178 459 133);(Pin 224180 459 193);(Pin 224183 459 253);(Pin 224185 460 26);(Pin 224187 460 86)];[(Pin 224206 444 34);(Pin 224208 456 893);(Pin 224211 459 74);(Pin 224213 459 134);(Pin 224215 459 194);(Pin 224217 459 254);(Pin 224219 460 27);(Pin 224221 460 87)];[(Pin 224240 444 35);(Pin 224242 456 894);(Pin 224244 459 75);(Pin 224246 459 135);(Pin 224248 459 195);(Pin 224250 459 255);(Pin 224252 460 28);(Pin 224254 460 88)];[(Pin 224273 444 36);(Pin 224275 456 895);(Pin 224277 459 76);(Pin 224279 459 136);(Pin 224281 459 196);(Pin 224283 459 256);(Pin 224285 460 29);(Pin 224287 460 89)]].
Definition active:=[(Pin 224305 440 593);(Pin 224306 455 276);(Pin 224308 457 7);(Pin 224309 457 33);(Pin 224310 457 59);(Pin 224311 457 85);(Pin 224312 457 111);(Pin 224313 457 137)].
Definition act i:=nth i active zero.
Definition cmp i j:=nth i (nth j cmps []) zero.
Definition out i j:=nth i (nth j gates []) zero.
Definition arg i:=slice (acc i 7) 4 0 3.
Definition expr i j:=match j with O=>VExprUniOp VUniNot (arg i)
 | S _=>VExprBinOp VBinEq (arg i) (RV.lit 3 (Z.of_nat j)) end.
Definition term i j:=VExprBinOp VBinLAnd (ref (act i)) (ref (cmp i j)).
Definition ps:=[123;134;440;444;455;456;457;459;460]%nat.
Definition check f i j :=
 shape_b f (linkof (act i)) 1 && drives_b f (linkof (out i j)) 1 (term i j) &&
 if (j=?0)%nat then true else drives_b f (linkof (cmp i j)) 1 (expr i j).
Lemma all : let f:=WbRobMask.cache ps in
 forallb (fun i=>forallb (check f i) (seq 0 6)) (seq 0 8)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma first i : (i<8)%nat -> drives (cmp i 0) 1 (expr i 0).
Proof. intro I. do 8 (destruct i;[vm_compute;reflexivity|]);lia. Qed.
Lemma validated i j : (i<8)%nat -> (j<6)%nat ->
 at_pin (act i) 1 /\ drives (out i j) 1 (term i j) /\ drives (cmp i j) 1 (expr i j).
Proof.
 intros I J. pose proof (proj1 (forallb_forall _ _) all i (proj2 (in_seq 8 0 i) ltac:(lia))) as C.
 pose proof (proj1 (forallb_forall _ _) C j (proj2 (in_seq 6 0 j) ltac:(lia))) as D.
 unfold check in D. rewrite !andb_true_iff in D. destruct D as [[A B] E].
 split;[exact (GprPositiveMask.width _ _ _ A)|]. split;[exact (GprPositiveMask.extract _ _ _ _ B)|].
 destruct j;[exact (first _ I)|]. exact (GprPositiveMask.extract ps (linkof (cmp i (S j))) _ (expr i (S j)) E).
Qed.
Lemma unpack st m j : (j<6)%nat ->
 (forall i,(i<8)%nat -> flag_of st (out i j)=Nat.eqb m i) ->
 NpcDeepLdIqRoute.owns st m j.
Proof.
 intros J T. split;[exact J|]. do 6 (destruct j;[exact (conj (conj (conj (conj (conj (conj (conj (T O ltac:(lia)) (T 1%nat ltac:(lia))) (T 2%nat ltac:(lia))) (T 3%nat ltac:(lia))) (T 4%nat ltac:(lia))) (T 5%nat ltac:(lia))) (T 6%nat ltac:(lia))) (T 7%nat ltac:(lia)))|]);lia.
Qed.
End NpcDeepLdIqCompare.
