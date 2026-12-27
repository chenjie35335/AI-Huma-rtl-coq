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
From Huma Require Import HumaDutStqFastTypeTree HumaDutStqFastTypeGate.
From Huma Require Import HumaDutStqFastTypeVec HumaDutStqFastTypeEval HumaDutStqFastTypePins.
From Huma Require Import HumaDutStqFastTypeQBDecodeTag HumaDutStqFastTypeQBPrefix HumaDutStqFastTypeQBGrantPins HumaDutStqFastTypeQBRank HumaDutStqFastTypeQBPack HumaDutStqFastTypeQBOrigin HumaDutStqFastTypeFlow HumaDutStqFastTypeAlu HumaDutReclaim.
From Huma Require Import HumaDutStqFastTypeQBDecodePort HumaDutStqFastTypeQBFree HumaDutStqFastTypeQBSelection HumaDutStqFastTypeQBSiblings HumaDutStqFastTypeQBUnion HumaDutStqFastTypeQBSlots.
Module StqFastTypeQBNonzero.
Import StqFastTypeQBDecodePort StqFastTypeQBGrantPins StqFastTypeQBPrefix StqFastTypeQBSiblings.
Definition zero i:=nth i [(ReadZero.L 153882 534 66);(ReadZero.L 154501 574 1040);(ReadZero.L 155157 574 1043);(ReadZero.L 155831 574 1045);(ReadZero.L 156587 574 1047);(ReadZero.L 157268 574 1049);(ReadZero.L 157993 574 1051);(ReadZero.L 158569 574 1053)] (ReadZero.L 0 0 0).
Definition anyg i:=nth i [(ReadZero.L 153879 531 528);(ReadZero.L 154497 573 43);(ReadZero.L 155156 573 46);(ReadZero.L 155825 573 48);(ReadZero.L 156581 573 50);(ReadZero.L 157262 573 52);(ReadZero.L 157987 573 54);(ReadZero.L 158558 573 56)] (ReadZero.L 0 0 0).
Lemma wiring i : (i<8)%nat ->
 drives (anyg i) 1 (VExprUniOp VUniOr (op (grant i))) /\
 drives (zero i) 1 (VExprUniOp VUniNeg (RV.resize 1 (op (anyg i)))) /\
 drives (stall i) 1 (VExprBinOp VBinBAnd (op (branches i)) (op (zero i))).
Proof. intro I. do 8 (destruct i;[vm_compute;repeat split;reflexivity|]);lia. Qed.
Lemma empty d st i : observed d st -> (i<8)%nat ->
 StqFastTypeQBOrigin.accepted st i -> need st i -> word st (id (grant i))<>0.
Proof.
 intros H I A N Z0. pose proof (demand _ _ _ H I A N) as Q.
 pose proof (StqFastTypeQBPack.available H _ I (proj2 (proj2 (proj2 A)))) as O.
 destruct (wiring _ I) as (X&Y&W).
 pose proof (proj1 (StqFastTypeQBUnion.links _ I)) as U.
 pose proof (proj2 (PhysicalPc.get d st H _ _ _ _ U)) as R. rewrite Z0 in R.
 assert (M:PhysicalGuard.read d st (id (anyg i)) false).
 { apply (compute _ _ H _ _ _ _ _ _ X). unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr].
   unfold rd in R. rewrite R. reflexivity. }
 pose proof (gate_neg _ _ H _ _ _ _ _ Y M) as V.
 pose proof (tap_bit _ _ H _ _ _ (ReadZero.width_of _ _ _ (proj2 (StqFastTypeQBDecodePort.wiring _ I)))) as B.
 unfold requested,StqFastTypeQBRank.branch in Q. rewrite Q in B.
 pose proof (gate_and _ _ H _ _ _ _ _ _ _ W B V) as S0.
 unfold drop in O. destruct i as [|i].
 - assert (P:drives (dropped 0) 1 (VExprBinOp VBinBOr (RV.lit 1 0) (op (stall 0)))) by (vm_compute;reflexivity).
   assert (G:PhysicalGuard.read d st (id (dropped 0)) true).
   { apply (compute _ _ H _ _ _ _ _ _ P). unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr].
     unfold PhysicalGuard.read in S0. rewrite S0. reflexivity. }
   rewrite (ReadRoute.bit_value _ _ _ _ G) in O. discriminate O.
 - destruct (drop_link i ltac:(lia)) as [_ P].
   pose proof (gate_or _ _ H _ _ _ _ _ _ _ P
     (tap_bit _ _ H _ _ _ (proj1 (StqFastTypeQBPrefix.muxes i ltac:(lia)))) S0) as G.
   rewrite (ReadRoute.bit_value _ _ _ _ G) in O. destruct (flag st (id (dropped i)));discriminate O.
Qed.
Lemma reserved start env s j : DutTrace.legal start env s (S j) ->
 StqFastTypeQBFree.free (fst (s (S j))) 0=false.
Proof.
 intro L. induction j as [|j IH];rewrite (StqFastTypeQBFree.edge _ _ _ _ 0 L ltac:(lia)).
 - rewrite (MatchPipeEdge.begin_reset _ _ _ _ L). reflexivity.
 - destruct (MatchDecodeBus.powered _);[|reflexivity].
   unfold StqFastTypeQBFree.update. rewrite (IH (DutEdge.previous _ _ _ _ L)).
   destruct (flag (fst (s (S j))) 89879),(flag (fst (s (S j))) 236994);reflexivity.
Qed.
Lemma nonempty x : 0<=x<2^32 -> x<>0 -> exists k,0<=k<32 /\ Z.testbit x k=true.
Proof.
 intros X N. destruct (existsb (fun j=>Z.testbit x (Z.of_nat j)) (seq 0 32)) eqn:E.
 - apply existsb_exists in E. destruct E as [j [J B]]. apply in_seq in J. exists (Z.of_nat j). split;[lia|exact B].
 - exfalso. apply N. apply Z.bits_inj. intro k. rewrite Z.bits_0.
   destruct (Z_lt_ge_dec k 0);[apply Z.testbit_neg_r;lia|].
   destruct (Z_lt_ge_dec k 32).
   + destruct (Z.testbit x k) eqn:V;[|reflexivity].
     assert (T:existsb (fun j=>Z.testbit x (Z.of_nat j)) (seq 0 32)=true).
     { apply existsb_exists. exists (Z.to_nat k). split;[apply in_seq;lia|rewrite Z2Nat.id by lia;assumption]. }
     rewrite E in T. discriminate T.
   + rewrite <- (Z.mod_small _ _ X) at 1. apply Z.mod_pow2_bits_high;lia.
Qed.
Theorem exists_tag start env s r i : DutTrace.legal start env s r -> (0<r)%nat -> (i<8)%nat ->
 StqFastTypeQBOrigin.accepted (fst (s r)) i -> need (fst (s r)) i ->
 exists k,0<k<32 /\ tag (fst (s r)) i k=true.
Proof.
 intros L R I A N. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (nonempty _ (proj1 (PhysicalPc.get _ _ H _ _ _ _ (proj1 (StqFastTypeQBUnion.links _ I))))
   (empty _ _ _ H I A N)) as [k [K T]].
 exists k. split;[|exact T]. destruct (Z.eq_dec k 0);[subst k|lia].
 destruct r;[lia|]. pose proof (StqFastTypeQBSelection.free_tag H i 0 I K T) as F.
 rewrite (reserved _ _ _ _ L) in F. discriminate F.
Qed.
End StqFastTypeQBNonzero.
