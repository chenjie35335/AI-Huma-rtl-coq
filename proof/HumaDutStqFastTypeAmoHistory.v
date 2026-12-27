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
From Huma Require Import HumaDutGprPermitPins HumaDutExLoadBits HumaDutStqFastTypeAmoDecode.
Import WbRobMask GprPermitFast.
From Huma Require Import HumaDutStqFastTypeAmoTree HumaDutStqFastTypeAmoBus.
Import StqFastTypeAmoTree.
Module B165 := StqFastTypeAmoBus.
From Huma Require Import HumaDutStqFastTypeAmoSlots HumaDutStqFastTypeAmoWire HumaDutStqFastTypeAmoCause
 HumaDutStqFastTypeAmoEdge HumaDutStqFastTypeAmoIssue HumaDutStqFastTypeScReg HumaDutStqStaReg HumaDutStqStaStage
 HumaDutStqStaRows HumaDutStqStaHistory HumaDutStqStaFields HumaDutStqStaMux HumaDutStq HumaDutStqUpdate.
Module StqFastTypeAmoHistory.
Import StqFastTypeAmoCause StqFastTypeAmoEdge.
Definition selected env (s:nat->IFF) m p t k :=
 exists i, (i<64)%nat /\ route (fst (s m)) (StqFastTypeAmoIssue.ports (port p)) i /\
 retained env s t m i /\ dispatched (fst (s (S t))) i k.
Definition uses env (s:nat->IFF) j p t k :=
 exists m, (0<m<j)%nat /\ StqWrite.flag_of (fst (s m)) (StqStaStage.advance p)=true /\
 (forall r,(m<=r<j)%nat -> MatchDecodeBus.powered (env r)=true) /\
 (forall r,(m<r<j)%nat -> StqWrite.flag_of (fst (s r)) (StqStaStage.advance p)=false) /\
 selected env s m p t k.
Definition ordinary env s j p :=
 forall t k,(k<8)%nat -> uses env s j p t k -> opcode s t k<>47.
Theorem source start env s j p :
 DutTrace.legal start env s (S j) -> StqStaStage.member_port p ->
 StqStaReg.prior (fst (s (S j))) p StqFastTypeScReg.atom<>0 ->
 exists t k, (k<8)%nat /\ uses env s (S j) p t k /\ opcode s t k=47.
Proof.
 induction j as [|j IH];intros L P V;
 rewrite (StqFastTypeScReg.step _ _ _ _ _ L (StqStaReg.checked p P) P) in V;
 unfold StqFastTypeScReg.next_value in V.
 - unfold MatchDecodeBus.powered in *. pose proof (MatchPipeEdge.begin_reset _ _ _ _ L) as Z.
   unfold MatchDecodeBus.powered in Z. rewrite Z in V. contradiction.
 - pose proof (DutEdge.previous _ _ _ _ L) as Q.
   destruct (flag (env (S j)) 2) eqn:R;[|contradiction].
   destruct (StqWrite.flag_of _ _) eqn:A.
   + destruct (Frame.at_edge _ _ _ _ Q) as [d H].
     destruct (used _ _ _ H P V) as [i [I [T C]]].
     destruct (history _ _ _ _ _ Q I C) as [t [k [B [K [D M]]]]].
     exists t,k. split;[exact K|]. split;[|exact M].
     exists (S j). split;[lia|]. split;[exact A|].
     split;[intros r U;replace r with (S j) by lia;exact R|]. split;[intros;lia|].
     exists i. exact (conj I (conj T (conj B D))).
   + assert (N:StqStaReg.prior (fst (s (S j))) p StqFastTypeScReg.atom<>0) by (intro M;rewrite M in V;contradiction).
     destruct (IH Q P N) as [t [k [K [[m [B [C [D [F G]]]]] X]]]].
     exists t,k. split;[exact K|]. split;[|exact X]. exists m.
     split;[lia|]. split;[exact C|]. split.
     * intros r U. destruct (Nat.eq_dec r (S j)) as [->|Z];[exact R|apply D;lia].
     * split;[|exact G]. intros r U. destruct (Nat.eq_dec r (S j)) as [->|Z];[exact A|apply F;lia].
Qed.
Theorem plain start env s j q p :
 DutTrace.legal start env s (S j) -> 0<=q<64 -> (0<j)%nat ->
 SqNextControl.fresh (fst (s j)) q=false ->
 StqStaReplay.winner env s j q=Some p -> ordinary env s j p ->
 SqNextControl.sc (SqNextPermit.controls s (S j) q)=false.
Proof.
 intros L Q J A F B. pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (StqStaHistory.chosen _ _ _ _ _ F) as I.
 assert (Z:StqStaReg.prior (fst (s j)) p StqFastTypeScReg.atom=0).
 { destruct j;[lia|]. destruct (Z.eq_dec (StqStaReg.prior (fst (s (S j))) p StqFastTypeScReg.atom) 0) as [T|N];[exact T|].
   destruct (source _ _ _ _ _ P I N) as [t [k [K [U O]]]]. exfalso;exact (B _ _ K U O). }
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 destruct (StqStaMux.execute _ _ H _ Q) as [X Y].
 pose proof (StqStaHistory.route _ _ _ _ q P) as D.
 cbn [SqNextPermit.controls]. unfold SqNextControl.next. rewrite A.
 cbn [SqNextControl.step SqNextControl.sc]. unfold SqNextControl.station,SqNextControl.atomic.
 rewrite X. unfold StqWrite.grab. rewrite Y. unfold StqStaMux.active,StqStaMux.packet. rewrite D,F.
 cbn [option_map]. rewrite StqFastTypeScPath.low,(StqFastTypeScPath.plain _ _ _ H I Z). reflexivity.
Qed.
End StqFastTypeAmoHistory.
