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
Module StqFastTypeQBDecodePort.
Import StqFastTypeTree StqFastTypeGate StqFastTypeEval StqFastTypeQBDecodeTag StqFastTypeQBGrantPins.
Definition need st i:=tagged (MatchPipe.slice st (MatchPipe.single (StqFastTypeFlow.raw i)) 5)=true.
Definition requested st i:=StqFastTypeQBRank.branch st i=true.
Lemma wiring i : (i<8)%nat ->
 let x:=StqFastTypePins.port i in
 drives (preds i) 1 (band (tap_expr 1 (t (root (bits x)) 22 7)) (op (valid x))) /\
 drives (branches i) 1 (band (op (preds i)) (op (StqFastTypeQBPack.entry i))).
Proof. intro I. do 8 (destruct i;[vm_compute;repeat split;reflexivity|]);lia. Qed.
Lemma predicate d st x p : observed d st -> checked (row_at cells) x -> StqFastTypeQBDecodeTag.verified (bits x)=true ->
 drives p 1 (band (tap_expr 1 (t (root (bits x)) 22 7)) (op (valid x))) ->
 tagged (StqWrite.cut (word st (id (raw x))) 0 5)=true -> PhysicalGuard.read d st (id p) true.
Proof.
 intros H (Q & T & A & D & E3 & E35 & E99) Z0 W. set (q:=queue x).
 destruct (StqFastTypeQBDecodeTag.vector _ _ H _ Q _ T Z0) as (z & P & S0).
 pose proof (MatchFtqBus.same _ _ _ _ _ P) as E.
 assert (U:atwidth (root (bits x)) 22).
 { destruct (bits x);cbn [tree root] in T |- *;
   [|destruct T as (_ & _ & _ & T)|destruct T as [_ [_ T]]];exact (width_of _ _ _ T). }
 destruct (good_tap d st H 5 (t (root (bits x)) 22 17) ltac:(lia)
   ltac:(split;[exact U|cbn [t offset size];lia])) as [L G].
 pose proof (upper_ok z (proj1 P)) as B.
 assert (J:pick st 5 (t (root (bits x)) 22 17)=upper z).
 { change (bitSlice (word st (id (root (bits x)))) 17 22=upper z).
   rewrite E,bitSlice_alt by lia. unfold bitSlice',upper. rewrite Z.shiftr_div_pow2 by lia.
   unfold upper in B. rewrite Z.shiftr_div_pow2 in B by lia. exact (Z.mod_small _ _ B). }
 rewrite J in G.
 assert (V:PhysicalGuard.read d st (id (valid x)) (accepts st q)).
 { destruct (good_tap d st H 1 (t q 43 10) ltac:(lia)
      ltac:(split;[exact Q|cbn [t offset size];lia])) as [K R].
   apply (compute _ _ H _ _ _ _ _ _ A). fold q.
   unfold ev,RV.resize,RV.cast,accepts in *. cbn [evalExpr sfbits]. rewrite R.
   destruct (bool1 _ K) as [b Z]. rewrite Z. destruct b;reflexivity. }
 assert (M:good d st 5 (op (raw x)) (if accepts st q then upper z else 0)).
 { split;[destruct (accepts _ _);lia|].
   apply (compute _ _ H _ _ _ _ _ _ D).
   apply Pack.resize_same;[lia|destruct (accepts _ _);lia|].
   unfold ev,band,repeat5,op,join,node,RV.cast. cbn [evalExpr sfbits].
   unfold ev in G. unfold PhysicalGuard.read in V. rewrite G,V.
   destruct (accepts st q).
   - change (value 5 (Z.land (upper z mod 2^5 mod 2^5) (Z.ones 5))=value 5 (upper z)).
     now rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ B) by lia.
   - change (value 5 (Z.land (upper z mod 2^5 mod 2^5) 0)=value 5 0). now rewrite Z.land_0_r. }
 rewrite StqWrite.cut_zero by lia.
 rewrite (MatchFtqBus.same _ _ _ _ _ M),(Z.mod_small _ _ (proj1 M)).
 destruct (accepts st q);[intro C|discriminate].
 unfold safe in S0. rewrite C in S0. change (Z.testbit z 7=true) in S0.
 assert (Y:ev d st (tap_expr 1 (t (root (bits x)) 22 7))=value 1 1).
 { destruct (good_tap d st H 1 (t (root (bits x)) 22 7) ltac:(lia)
      ltac:(split;[exact U|cbn [t offset size];lia])) as [K R].
   change (ev d st (tap_expr 1 (t (root (bits x)) 22 7))=value 1 (bitSlice (word st (id (root (bits x)))) 7 8)) in R.
   rewrite E in R. rewrite <-Reclaim.extract in S0 by lia. apply Z.eqb_eq in S0.
   change (bitSlice z 7 8=1) in S0. now rewrite S0 in R. }
 apply (compute _ _ H _ _ _ _ _ _ W).
 unfold ev,band,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in Y. rewrite Y.
 unfold op,node. cbn [evalExpr]. unfold PhysicalGuard.read in V. rewrite V. reflexivity.
Qed.
Theorem demand d st i : observed d st -> (i<8)%nat -> StqFastTypeQBOrigin.accepted st i ->
 need st i -> requested st i.
Proof.
 intros H I (_&_&_&Y) B. destruct (wiring _ I) as [W C].
 destruct (StqFastTypeQBPack.links _ I) as [A [_ T]].
 pose proof (StqFastTypeQBPrefix.muxes _ I) as [Z0 _].
 pose proof (LoadLogic.gate_neg _ _ H _ _ _ _ _ (proj1 (proj2 (StqFastTypeQBPack.links _ I)))
   (tap_bit _ _ H _ _ _ Z0)) as V.
 pose proof (LoadLogic.gate_and _ _ H _ _ _ _ _ _ _ T (tap_bit _ _ H _ _ _ A) V) as G.
 unfold StqFastTypeQBPack.lane in Y. rewrite (ReadRoute.bit_value _ _ _ _ G),andb_true_iff in Y.
 pose proof (tap_bit _ _ H _ _ _ A) as P. rewrite (proj1 Y) in P.
 pose proof (predicate d st _ _ H (StqFastTypePins.each _ I) (pins _ I) W) as F.
 rewrite (proj2 (StqFastTypeAlu.ids _ I)) in F.
 exact (ReadRoute.bit_value _ _ _ _ (LoadLogic.gate_and _ _ H _ _ _ _ _ _ _ C (F B) P)).
Qed.
End StqFastTypeQBDecodePort.
