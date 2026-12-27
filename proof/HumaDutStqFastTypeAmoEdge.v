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
From Huma Require Import HumaDutStqFastTypeAmoSlots HumaDutStqFastTypeAmoCond HumaDutStqFastTypeAmoWrite
 HumaDutStqFastTypeAmoExpose HumaDutStqFastTypeAmoWire HumaDutStqFastTypeAmoCause HumaDutMatchDiagTrace.
Module StqFastTypeAmoEdge.
Import StqFastTypeAmoSlots StqFastTypeAmoCond StqFastTypeAmoWire StqFastTypeAmoCause.
Local Opaque current stages.
Definition update st i:=flag st (id (enable (item i))).
Definition chosen st i:=word st (id (cell127 i))=1.
Lemma edge start env s j i :
 DutTrace.legal start env s (S j) -> (i<64)%nat ->
 let st:=fst (s j) in chosen (fst (s (S j))) i ->
 MatchDecodeBus.powered (env j)=true /\
 (if update st i then hit st (StqFastTypeAmoWrite.ports i) 127 else chosen st i).
Proof.
 intros L I st Y. destruct (wires i I) as (E & W & D & V & F & R).
 destruct (DutEdge.at_edge _ _ _ _ L) as [e [G U]].
 pose proof (Capture.capture _ _ _ G U _ _ _ R) as A.
 set (a:=item i) in *.
 change (word (fst (s (S j))) (id (cell127 i))=bitSlice (word st (id (dst a))) 127 (127+1)) in A.
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H P]].
 pose proof (MatchDecodeBus.mask d st _ _ _ 165 _ _ _ H P F ltac:(lia) (B165.evaluate d st _ H V)) as M.
 unfold chosen in Y. rewrite A,M in Y. destruct (MatchDecodeBus.powered _);[|discriminate Y].
 split;[reflexivity|].
 apply Z.eqb_eq in Y. rewrite Reclaim.extract in Y by lia.
 pose proof (B165.slice d st (bus a) 70 95 _ H V ltac:(lia) ltac:(lia) ltac:(cbn;lia) eq_refl) as S0.
 change (bitSlice (B165.val st (bus a)) 70 (70+95)= bitSlice (word st (id (result a))) 70 (70+95)) in S0.
 assert (B:Z.testbit (word st (id (result a))) 127=true).
 { pose proof (f_equal (fun z=>Z.testbit z 57) S0) as Z. cbv beta in Z.
   rewrite !MatchDiagTrace.slice_bits in Z by lia. exact (eq_trans (eq_sym Z) Y). }
 destruct (row _ I) as [[X N] _].
 pose proof (B165.evaluate d st _ H X) as T. rewrite N in T.
 rewrite (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux d st H _ _ _ 165 _ _ _ _ _ _ D ltac:(lia)
   (tap_bit _ _ H _ _ _ E) (PhysicalPc.get d st H _ _ _ _ W) T)) in B.
 unfold update. fold a. fold st in B. destruct (flag st (id (enable a)));[exact B|].
 exact (StqFastTypeAmoExpose.row_value _ _ H i I B).
Qed.
Definition retained env (s:nat->IFF) t j i :=
 (S t<j)%nat /\ MatchDecodeBus.powered (env (S t))=true /\ update (fst (s (S t))) i=true /\
 forall u,(S t<u<j)%nat -> MatchDecodeBus.powered (env u)=true /\ update (fst (s u)) i=false.
Theorem history start env s j i :
 DutTrace.legal start env s (S j) -> (i<64)%nat ->
 chosen (fst (s (S j))) i ->
 exists t k, retained env s t (S j) i /\ (k<8)%nat /\
   dispatched (fst (s (S t))) i k /\ opcode s t k=47.
Proof.
 induction j as [|j IH];intros L I Y;destruct (edge _ _ _ _ _ L I Y) as [R A].
 - rewrite (MatchPipeEdge.begin_reset _ _ _ _ L) in R;discriminate.
 - pose proof (DutEdge.previous _ _ _ _ L) as P.
   destruct (update _ _) eqn:D.
   + destruct (writing _ _ _ _ _ P I A) as [k K]. exists j,k. split;[|exact K].
     split;[lia|]. split;[exact R|]. split;[exact D|intros;lia].
   + destruct (IH P I A) as [t [k [[B [C [M H]]] K]]]. exists t,k. split;[|exact K].
     split;[lia|]. split;[exact C|]. split;[exact M|]. intros u U.
     destruct (Nat.eq_dec u (S j)) as [->|F];[exact (conj R D)|apply H;lia].
Qed.
End StqFastTypeAmoEdge.
