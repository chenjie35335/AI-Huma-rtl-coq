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
From Huma Require Import HumaDutStqFastTypeReplay HumaDutStqFastTypeEval HumaDutStqFastTypeLink
 HumaDutGprOriginLink HumaDutSeqFetch.
Module StqFastTypeStore.
Import StqFastTypeReplay StqFastTypeEval.
(* The decoder classifies the seven-bit opcode. Unsupported funct3 values
   are a separate legality condition. The queue page-fault bit (10) reaches
   bit 8 of the same 212-bit rename packet; it gates type generation. *)
Definition clean snapshots j i :=
 let z:=GprOrigin.source snapshots j i in z<>0 /\ blocked z=0.
Lemma cleanb snapshots j i :
 clean snapshots j i <-> (negb (GprOrigin.source snapshots j i =? 0) &&
    (blocked (GprOrigin.source snapshots j i) =? 0))=true.
Proof. unfold clean. rewrite andb_true_iff,negb_true_iff,Z.eqb_neq,Z.eqb_eq. reflexivity. Qed.
Lemma codes start env snapshots j i :
 DutTrace.legal start env snapshots j -> (i<8)%nat -> (0<j)%nat ->
 let x:=MatchReplay.dispatched snapshots j i in let z:=GprOrigin.source snapshots j i in
 classes (x mod 128) (fst (SqNextReplay.selected snapshots j i))
    (negb (z=?0) && (blocked z=?0)).
Proof.
 destruct j as [|j];[lia|]. intros L I _ x z.
 rewrite (StqFastTypeLink.selected _ _ _ _ _ L I). fold z.
 destruct (z=?0) eqn:Z.
 - apply Z.eqb_eq in Z. rewrite Z. split;symmetry;apply andb_false_r.
 - apply Z.eqb_neq in Z. unfold x.
   rewrite (GprOriginLink.same_packet _ _ _ _ _ L I Z).
   exact (row _ _ _ _ (RobPhysical.index (fst (snapshots (S j))) i) L).
Qed.
Lemma small x : LoadHistory.key x mod 128 = x mod 128.
Proof.
 rewrite SeqFetch.key_low. unfold LoadHistory.opcode.
 rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.pow_0_r,Z.div_1_r. reflexivity.
Qed.
Lemma store_opcode x : StqProtocol.stores (LoadHistory.key x)=true -> x mod 128=35.
Proof.
 rewrite <- small. unfold StqProtocol.stores. rewrite !orb_true_iff,!Z.eqb_eq.
 intros [<- | [<- | <-]];reflexivity.
Qed.
Lemma load_opcode x : LoadHistory.loads (LoadHistory.key x)=true -> x mod 128=3.
Proof.
 rewrite <- small. unfold LoadHistory.loads. rewrite !orb_true_iff,!Z.eqb_eq.
 intros [<- | [<- | [<- | [<- | <-]]]];reflexivity.
Qed.
Theorem store start env snapshots j i :
 DutTrace.legal start env snapshots j -> (i<8)%nat -> (0<j)%nat ->
 StqProtocol.stores (LoadHistory.key (MatchReplay.dispatched snapshots j i))=true ->
 (fst (SqNextReplay.selected snapshots j i)=6 <-> clean snapshots j i).
Proof.
 intros L I J S. rewrite <- Z.eqb_eq,(proj1 (codes _ _ _ _ _ L I J)),(store_opcode _ S),cleanb.
 reflexivity.
Qed.
Theorem load start env snapshots j i :
 DutTrace.legal start env snapshots j -> (i<8)%nat -> (0<j)%nat ->
 LoadHistory.loads (LoadHistory.key (MatchReplay.dispatched snapshots j i))=true ->
 (fst (SqNextReplay.selected snapshots j i)=5 <-> clean snapshots j i).
Proof.
 intros L I J S. rewrite <- Z.eqb_eq,(proj2 (codes _ _ _ _ _ L I J)),(load_opcode _ S),cleanb.
 reflexivity.
Qed.
Theorem ordinary start env snapshots j i :
 DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
 Priority.event (env j) (env (S j)) (fst (snapshots j)) i ->
 RobHistory.redirects env snapshots j ->
 let x:=MatchReplay.dispatched snapshots j i in
 let ty:=fst (SqNextReplay.selected snapshots j i) in
 let pf:=blocked (GprOrigin.source snapshots j i) in
 (StqProtocol.stores (LoadHistory.key x)=true -> (ty=6 <-> pf=0)) /\
 (LoadHistory.loads (LoadHistory.key x)=true -> (ty=5 <-> pf=0)).
Proof.
 intros L I E R x ty pf.
 pose proof (StqFastTypeReplay.selected _ _ _ _ _ L I E
   (or_intror (RobHistory.valid_redirect _ _ _ _ R))) as [A B].
 fold x ty pf in A,B. split;intro S.
 - rewrite <- Z.eqb_eq,A,(store_opcode _ S). exact (Z.eqb_eq pf 0).
 - rewrite <- Z.eqb_eq,B,(load_opcode _ S). exact (Z.eqb_eq pf 0).
Qed.
End StqFastTypeStore.
