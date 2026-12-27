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
From Huma Require Import HumaDutStateNextFresh HumaDutStateNextInput HumaDutRobMask HumaDutExMulMask.
From Huma Require Import HumaDutStateNextGrant HumaDutWbRobMask.
From Huma Require Import HumaDutStateNextMuxTree HumaDutStateNextOnehot HumaDutStateNextMerge
 HumaDutStateNextMap HumaDutTrapLogic HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutStateNextPriority HumaDutStateNextChoose HumaDutMoveTree.
From Huma Require Import HumaDutSpecRetire HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutStateNextTag HumaDutMatchFtqLogic.
Module SpecArch.
Import StateNextMap StateNextBundlePins.
Definition cmp i:=atn [L 212169 218 652;L 212172 219 36;L 212174 219 441;L 212176 219 848;L 212178 220 271;L 212180 220 682;L 212182 221 119;L 212185 221 536] i.
Definition gate i:=L (nth i [212171;212173;212175;212177;212179;212181;212183;212186] 0) 318 (145+i).
Lemma pins i:(i<8)%nat ->
 drives (cmp i) 1 (not5 (tap_expr 6 (Dest.tag i))) /\
 drives (gate i) 1 (land (tap_expr 1 (Dest.live i)) (op (cmp i))).
Proof. intro I. do 8 (destruct i;[vm_compute;split;reflexivity|]);lia. Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Hypothesis NZ:forall i,(i<8)%nat -> Reclaim.enabled st i=true -> Dest.dest st i<>0.
Lemma low i:(i<8)%nat -> ev d st (op (gate i))=value 1 0.
Proof.
 intro I. destruct (pins i I) as [C A].
 destruct (DestTrace.verified _ I) as [P [_ [Q _]]].
 destruct (good_tap _ _ H 6 _ ltac:(lia) P) as [X V].
 change (0<= Dest.dest st i < 2^6) in X.
 change (ev d st (tap_expr 6 (Dest.tag i)) = value 6 (Dest.dest st i)) in V.
 assert (T:ev d st (op (cmp i))=value 1 (Z.b2z (Dest.dest st i =? 0))).
 { apply (compute _ _ H _ _ _ _ _ _ C).
   unfold not5,ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite V.
   change (value 1 (Z.land ((Z.b2z (Dest.dest st i mod 2^6 =? 0) mod 2) mod 2) 1) =
      value 1 (Z.b2z (Dest.dest st i =? 0))).
   rewrite (Z.mod_small _ _ X). destruct (Dest.dest st i =? 0);reflexivity. }
 destruct (good_tap _ _ H 1 _ ltac:(lia) Q) as [Y U].
 pose proof (Reclaim.permission d st H i I) as R.
 change ((pick st 1 (Dest.live i)=?1)=Reclaim.enabled st i) in R.
 destruct (bool1 _ Y) as [b E]. rewrite E in R,U.
 apply (compute _ _ H _ _ _ _ _ _ A).
 unfold land,ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite U,T.
 destruct b;[rewrite (proj2 (Z.eqb_neq _ _) (NZ i I (eq_sym R)));reflexivity|].
 destruct (Dest.dest st i =?0);reflexivity.
Qed.
Definition requests:=Select.tree 1 (op (gate 0)) (op (gate 1)) (op (gate 2)) (op (gate 3)) (op (gate 4)) (op (gate 5)) (op (gate 6)) (op (gate 7)).
Lemma inactive:PhysicalGuard.read d st 212190 false.
Proof.
 assert (Z:ev d st requests=value 8 0).
 { unfold requests,Select.tree.
   change (ev d st requests=value (2*4) (both 4 (both 2 (both 1 0 0) (both 1 0 0)) (both 2 (both 1 0 0) (both 1 0 0)))).
   unfold requests,Select.tree.
   refine (evaluate_join d st 4 _ _ _ _ ltac:(lia) _ _);
   refine (evaluate_join d st 2 _ _ _ _ ltac:(lia) _ _);
   refine (evaluate_join d st 1 _ _ _ _ ltac:(lia) _ _);apply low;lia. }
 apply (compute _ _ H 212190 1 323 191 (VExprUniOp VUniOr requests) _ ltac:(vm_compute;reflexivity)).
 unfold ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite Z. reflexivity.
Qed.
End Run.
End SpecArch.
