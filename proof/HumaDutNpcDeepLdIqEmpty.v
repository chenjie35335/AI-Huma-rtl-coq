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
From Huma Require Import HumaDutGprOriginCommit HumaDutSqNextReplay HumaDutSqNextDispatch
 HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutMatchPipeEdge HumaDutMatchRoutes HumaDutMatchPath
 HumaDutMatchMux HumaDutMatchReplay HumaDutWbRobRest HumaDutWbRobCapture HumaDutStq
 HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutSqNextControl HumaDutSqNextPermit HumaDutMemReadyPermit
 HumaDutStqFastTypeOpen HumaDutStqFastTypeScPath HumaDutReclaim HumaDutCsrIrq HumaDutSqNextPins
 HumaDutLoadAddress HumaDutArbBus HumaDutStqTrace HumaDutReadRoute.
From Huma Require Import HumaDutExLoadBits HumaDutStqFastTypeScMask HumaDutStqFastTypeScEncoder
 HumaDutStqFastTypeScPrefix HumaDutStqFastTypeScGrow HumaDutStqFastTypeScShift.
From Huma Require Import HumaDutNpcDeepLdPickMask HumaDutNpcDeepLdPickEncode HumaDutStqFastTypeQValid.
From Huma Require Import HumaDutResultCheck HumaDutNpcBankCheck.

From Huma Require Import HumaDutNpcDeepLdState HumaDutLdOwnerRead HumaDutPc.

Module NpcDeepLdIqEmpty.
Import NpcBankCheck NpcDeepLdState.
Definition outputs64:=[(L 129608 13 447);(L 130033 13 520);(L 130441 13 529);(L 130856 13 538);(L 131265 13 547);(L 131646 13 556);(L 132082 13 565);(L 132476 13 575);(L 132835 13 584);(L 133233 13 593);(L 133624 13 602);(L 134036 13 611);(L 134472 13 620);(L 134889 13 629);(L 135284 13 638);(L 135678 13 647);(L 136075 13 656);(L 136470 13 665);(L 136908 13 674);(L 137342 13 683);(L 137737 13 692);(L 138120 13 701);(L 138523 13 710);(L 138907 13 719);(L 139343 13 728);(L 139777 13 737);(L 140183 13 746);(L 140564 13 755);(L 140962 13 764);(L 141348 13 773);(L 141784 13 782);(L 142221 13 791);(L 142618 13 800);(L 143007 13 809);(L 143406 13 818);(L 143788 13 827);(L 144218 13 836);(L 144655 13 845);(L 145063 13 854);(L 145452 13 863);(L 145848 13 872);(L 146238 13 881);(L 146655 13 890);(L 147091 13 899);(L 147504 13 908);(L 147898 13 917);(L 148294 13 926);(L 148689 13 935);(L 149090 13 944);(L 149526 13 953);(L 149957 13 962);(L 150349 13 971);(L 150737 13 980);(L 151138 13 989);(L 151526 13 998);(L 151960 13 1007);(L 152398 13 1017);(L 152804 13 1026);(L 153198 13 1037);(L 153590 13 1046);(L 153993 13 1055);(L 154398 13 1064);(L 154809 13 1073);(L 155221 13 1082)].
Definition pages:=[13;855;856]%nat.
Definition memo:=map (fun n=>existsb (Z.eqb (Z.of_nat n)) (map Z.of_nat pages)) (seq 0 857).
Definition r q:=nth q outputs64 (L 0 0 0).
Definition pin q:=slot (route (Z.of_nat q)).
Definition whole q:=Tap (id (r q)) 1 None (ReadZero.page (r q)) (idx (r q)).
Definition cat l r:=ArbBus.Cat l r.
Definition wire1 n:=match n with O=>ArbBus.Zero 1 | S i=>ArbBus.Wire 1 (whole i) end.
Fixpoint build h n:=match h with O=>wire1 n | S j=>cat (build j (n+Nat.pow 2 j)%nat) (build j n) end.
Definition empty:=build 6 1.
Definition lower:=build 6 0.
Definition check f i:=(id (pin i)=?LdOwnerRead.ff (Z.of_nat i) 24) && widthb f (pin i) 4 &&
 drive f (r i) 1 (VExprUniOp VUniNot (op (pin i))).
Lemma wires:forallb (check (ResultCheck.cache memo)) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma pins i:(i<64)%nat -> id (pin i)=LdOwnerRead.ff (Z.of_nat i) 24 /\
 atwidth (pin i) 4 /\ drives (r i) 1 (VExprUniOp VUniNot (op (pin i))).
Proof.
 intros I. pose proof (proj1 (forallb_forall _ _) wires i ltac:(apply in_seq;lia)) as X.
 unfold check in X. rewrite !andb_true_iff,Z.eqb_eq in X. destruct X as [[A B] C].
 exact (conj A (conj (width_ok _ _ _ B) (drive_ok _ _ _ _ C))).
Qed.
Lemma valid i:(i<64)%nat -> ArbBus.valid (ArbBus.Wire 1 (whole i)).
Proof.
 intro I. split;[lia|]. split;[exact (width_of _ _ _ (proj2 (proj2 (pins _ I))))|reflexivity].
Qed.
Lemma width h n:ArbBus.width (build h n)=Z.of_nat (Nat.pow 2 h).
Proof.
 revert n. induction h;intros n;[destruct n;reflexivity|].
 cbn [build cat ArbBus.width]. rewrite !IHh,Nat.pow_succ_r by lia. lia.
Qed.
Lemma banks h n:(n+Nat.pow 2 h<=65)%nat -> ArbBus.valid (build h n).
Proof.
 revert n. induction h;intros n N.
 - destruct n;[cbn;lia|]. apply valid. cbn in N;lia.
 - rewrite Nat.pow_succ_r in N by lia. cbn [build cat ArbBus.valid].
   assert (X:(0<Nat.pow 2 h)%nat) by (pose proof (Nat.pow_nonzero 2 h ltac:(lia));lia).
   split;[apply IHh;lia|]. split;[apply IHh;lia|]. rewrite !width. lia.
Qed.
End NpcDeepLdIqEmpty.
