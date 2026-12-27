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
 HumaDutReclaim HumaDutCsrIrq HumaDutSqNextPins HumaDutLoadAddress HumaDutArbBus HumaDutStqTrace
 HumaDutReadRoute.
From Huma Require Import HumaDutSqCursor HumaDutStqUpdate HumaDutSqNextCert HumaDutStqDataForward HumaDutArbMarks HumaDutStqDataPath HumaDutRobDoneTally.
Import Stq StqWrite.
From Huma Require Import HumaDutNpcNextGates HumaDutNpcNextExpect HumaDutNpcNextCarry
 HumaDutNpcNextTable HumaDutNpcNextPort HumaDutWbRobCommit HumaDutSqNextWb HumaDutSqNextFields
 HumaDutSqNextEntries HumaDutRobDoneProgress.
From Huma Require Import HumaDutStqCommit HumaDutNpc HumaDutLdEnable HumaDutSqNextGeneration.

From Huma Require Import HumaDutLdOwnerClass HumaDutRobDoneOffers.

From Huma Require Import HumaDutStqFastTypeQFree HumaDutMemReadyStore HumaDutMemReadyRing.
From Huma Require Import HumaDutStqFastTypeQWalk.

From Huma Require Import HumaDutStqArray.



From Huma Require Import HumaDutRobDoneDispatch.
From Huma Require Import HumaDutRobDoneSend.

From Huma Require HumaStoreChecker.

From Huma Require Import HumaDutStqFastTypeQStep HumaDutStqFastTypeQWalk HumaDutStqFastTypeQClamp.
Module StqFastTypeQRewind.
Import StqFastTypeQStep StqFastTypeQFree StqFastTypeQClamp StqFastTypeQWalk.
Lemma reduced d st : observed d st -> MemReadyRing.count st<=64 -> flag st 89879=false -> kept st<=amount st.
Proof.
 intros H C F. destruct (unflushed _ _ H C F) as [T0 U].
 destruct (PhysicalPc.get _ _ H 117541 6 784 221 ltac:(vm_compute;auto)) as [X A].
 pose proof (join_value d st 1 6 (RV.lit 1 0) (node 117541) 0 _ ltac:(lia) ltac:(lia) eq_refl A) as B.
 rewrite Done.joined,Z.mul_0_l,Z.add_0_l in B by lia.
 assert (S:PhysicalGuard.read d st 117543 (word st 117541 <? amount st)).
 { apply (compute _ _ H 117543 1 784 251 (VExprBinOp VBinLt prior (node 117306)) _ ltac:(vm_compute;reflexivity)).
   change (ev d st prior=value 7 (word st 117541)) in B.
   unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in B,U. rewrite B,U.
   change (value 1 (Z.land ((Z.b2z ((word st 117541 mod 2^7) <? (amount st mod 2^7)) mod 2) mod 2) 1) =
     value 1 (Z.b2z (word st 117541 <? amount st))).
   rewrite (Z.mod_small _ _ T0),(Z.mod_small (word st 117541) (2^7) ltac:(lia)).
   destruct (_ <? _);reflexivity. }
 set (a:=Tap 117469 64 (Some 63) 513 123).
 pose proof (RobFlags.bit_at d st H a ltac:(vm_compute;repeat constructor;discriminate)) as J.
 pose proof (LdOwnerClass.both _ _ H (Pin 117544 784 307) (tap_expr 1 a) (node 117543)
    _ _ ltac:(vm_compute;reflexivity) J S) as V.
 assert (M:flag st 117544 = (pick st 1 a=?1) && (word st 117541 <? amount st)) by exact (ReadRoute.bit_value _ _ _ _ V).
 rewrite <- M in V.
 pose proof (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto)) as W.
 pose proof (LoadLogic.mux _ _ H 279557 786 24 7 117544 prior (node 117306) _ (word st 117541) _
   ltac:(vm_compute;reflexivity) ltac:(lia) V (conj (A:=0<=word st 117541<2^7) ltac:(lia) B) (unflushed _ _ H C F)) as D.
 assert (T:drives (Pin 117545 786 49) 7 (VExprCond (node 236994) (node 279557) (node 117306))) by
   (vm_compute;reflexivity).
 pose proof (Stq.result _ _ H _ _ _ _ T (proj2 (LoadLogic.mux _ _ H _ _ _ 7 _ _ _ _ _ _ T ltac:(lia) W D (unflushed _ _ H C F)))) as E.
 change (kept st=(if flag st 236994 then if flag st 117544 then word st 117541 else amount st else amount st)) in E.
 rewrite E,M. destruct (flag st 236994),(pick st 1 a=?1),(word st 117541 <? amount st) eqn:Y;cbn [andb];try lia.

Qed.
Lemma previous start env s t q p :
 DutTrace.legal start env s (S t) -> DutTrace.signal (env t) reset_n_id 1 1 ->
 let st:=fst (s t) in let after:=fst (s (S t)) in flag st 89879=false ->
 MemReadyRing.count st<=64 -> delta st q<amount st -> protected_at st q ->
 0<=p<64 -> SqNextControl.fresh st p=false -> delta after p<MemReadyRing.count after ->
 delta st p<MemReadyRing.count st.
Proof.
 intros L R st after F C D [P J] Q X Y.
 pose proof (DutEdge.previous _ _ _ _ L) as O. destruct (Frame.at_edge _ _ _ _ O) as [d H].
 pose proof (reduced _ _ H C F) as B. pose proof (StqFastTypeQFree.limit _ _ H C) as U.
 fold st in U,B. fold (amount st) in U. destruct (clamp _ _ H C F) as [_ T]. fold st in T.
 assert (K:delta st q<kept st) by (destruct (flag st 236994) eqn:E;[apply J|rewrite T];auto).
 destruct (PhysicalPc.get _ _ H 279553 3 119 187 ltac:(vm_compute;auto)) as [M _].
 fold st in M. fold (pop st) in M.
 pose proof (WbRobCommit.running _ _ _ _ O R) as E. fold st in E.
 destruct (next _ _ _ _ L) as [A N]. fold st after in A,N. rewrite E in A,N.
 rewrite Z.mod_small in N by lia. rewrite N in Y.
 assert (G:delta st p=delta after p+pop st).
 { rewrite <- (Z.mod_small (delta after p+pop st) 64 ltac:(pose proof (Z.mod_pos_bound (p-SqCursor.head after) 64 ltac:(lia));unfold delta in *;lia)).
   unfold delta. rewrite A,Z.add_mod_idemp_l by lia.
   rewrite <- (Z.add_mod_idemp_l (p-_) (pop st) 64), Zminus_mod_idemp_r, Z.add_mod_idemp_l by lia. f_equal. lia. }
 destruct (Z_lt_ge_dec (delta st p) (MemReadyRing.count st));[assumption|].
 exfalso. apply (Bool.diff_true_false). refine (eq_trans (eq_sym (proj2 (exact_range _ _ H C p Q) _)) X).
 fold st. fold (amount st). lia.
Qed.
End StqFastTypeQRewind.
