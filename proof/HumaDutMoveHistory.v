From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutFetchLine.

From Huma Require Import HumaDutSeqFetch HumaDutPclenShared HumaDutMatchSource
 HumaDutMatchFtqRead HumaDutMatchFtqOrigin HumaDutMatchFront HumaDutStq
 HumaDutNpcTrace HumaDutGprOrigin HumaDutGprOriginCert HumaDutGprCommit
 HumaDutGprSplit HumaDutGprTrace HumaDutNoWriteTrace HumaDutNoWrite HumaDutWb
 HumaDutGprAddr HumaDutGprData HumaDutRobFlags HumaDutRetire HumaDutCsrIrq
 HumaDutRobMask HumaDutReadTrace HumaDutStqProtocol HumaDutChecker HumaDutMatchReplay.

From Huma Require Import HumaDutSequential HumaDutStqFastOrigin HumaDutStqStaOrigin
 HumaDutStqStaWitness HumaDutStqFastCombined HumaDutStqDataVersion HumaDutStqTrace
 HumaDutSqNextReplay HumaDutSqNextPermit HumaDutSqNextGeneration HumaDutMatchRobPath
 HumaDutSqNormal HumaDutMemStep HumaDutUpstream HumaDutStoreBus HumaDutStoreTrace
 HumaDutLdStep HumaDutLdEnable HumaDutLdRefine HumaDutLoadTrace HumaDutSlotsBank2
 HumaDutCapture3 HumaDutSlotsBank3 HumaDutCapture2 HumaDutCapture1 HumaDutSlotsBank1 HumaDutNoWrite HumaDutCommit HumaDutStqFastCode HumaDutStqFastSingle HumaDutStqFastPayload HumaDutStqFastOutputs HumaDutStqFastChecker HumaDutStoreLanes
 HumaDutDestTrace HumaDutStoreDecode HumaDutStoreDecodeData HumaDutLoadAddress HumaStore HumaDutGprNoRd.
From Huma Require Import HumaDutStqFastTypeAlu HumaDutNormalBank HumaDutCsrRoute HumaDutCsrNormalMasks
 HumaDutGprPositiveLookup HumaDutGprOriginCommit HumaDutStqFastTypeNormal
 HumaDutGprOriginMatch HumaDutRefinement HumaDutGprArithmetic HumaDutResultRd
 HumaDutUValue HumaDutExLoadReplay.
From Huma Require Import HumaDutMemAlign HumaDutArithmetic HumaDutUpperExecution HumaDutAddImmediate HumaDutArbReplay
 HumaDutNpcNextIndirect HumaDutNpcNextStep HumaDutSeqCompare HumaDutUpper HumaDutRdDecode
 HumaDutRdPlan HumaDutRdLookup HumaDutResult HumaDutResultPath HumaDutExAlu.
From Huma Require Import HumaDutAddProducer HumaDutPrf HumaDutWbRobCommit HumaDutArbResults
 HumaDutRs1Rows HumaDutRs1Decode HumaDutReadTree HumaDutReadTree15 HumaDutReadRoute
 HumaDutRead HumaDutReadLanes HumaDutStqDataVersion HumaDutStqDataFold HumaDutReadZero
 HumaDutNpcNextField HumaDutStatusBits.
From Huma Require Import HumaDutAddMove HumaDutStateNextInput HumaDutStateNextSource HumaDutMatchDecodeBus
 HumaDutWbRobFinal HumaDutWbRobGeneration HumaDutWbRobOwned HumaDutWbRobRetained HumaDutRobDoneHistory HumaDutRobDonePhysical.
From Huma Require Import HumaDutMoveFlow HumaDutMoveSample HumaDutMoveTree HumaDutStqFastTypeFault
 HumaDutMatchPipeEdge HumaDutMatchReplay HumaDutMatchLatch HumaDutMatchExtract HumaDutStqWrite
 HumaDutGprOriginMatch HumaDutGprOrigin HumaDutGprLastOp HumaDutWbRobNonzero HumaDutWbRobOrdinary
 HumaDutStqFastTypeNormal HumaDutGprOriginCommit HumaDutMoveProtected HumaDutRobDonePort HumaDutWbRobSource.
From Huma Require Import HumaDutSpecAligned HumaDutSpecLink HumaDutSpecLast HumaDutMoveLatch HumaDutStqFastTypeReplay HumaDutMoveRename.
From Huma Require Import HumaDutGprPositiveFlow HumaDutGprPositiveReplay HumaDutGprPositiveOp HumaDutStateNextFresh.
Module MoveHistory.
Local Opaque SpecAligned.agreement SpecLink.agreement SpecLink.visible SpecLink.writer.
Import MoveLatch Sequential WbRobRetained.
Lemma enabled start env s p m :
 DutTrace.legal start env s (S p) -> (m<8)%nat ->
 let st:=fst (s (S p)) in fst (fst (MatchDecodeBus.decoded st m)) mod 128=19 ->
 Fault.db st m=0 -> StateNextInput.disabled st m=false.
Proof.
 intros L M st Op Z.
 pose proof (GprPositiveReplay.decoded_ok _ _ _ _ _ L M) as V.
 assert (W:GprPositiveOp.writer (fst (fst (MatchDecodeBus.decoded st m)) mod 128)).
 { rewrite Op. right. vm_compute;auto 12. }
 pose proof (proj1 (proj2 (V W Z))) as X.
 assert (K:ReadZero.id (StateNextFresh.fp (StateNextFresh.port m))=
    GprPositiveFlow.dec GprPositiveFlow.Fp m) by (do 8 (destruct m;[reflexivity|]);lia).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj1 (StateNextInput.ports_ok _ M)) as T.
 pose proof (proj1 (PhysicalPc.get d st H _ _ _ _ T)) as R.
 unfold StateNextInput.disabled,flag. rewrite K in R |- *.
 change (StqWrite.cut (word st (GprPositiveFlow.dec GprPositiveFlow.Fp m)) 0 1=0) in X.
 rewrite StqWrite.cut_zero,Z.mod_small in X by lia. rewrite X. reflexivity.
Qed.
Definition aligned env s k i x :=
 let st:=fst (s k) in let n:=RobPhysical.index st i in
 forall t m,WbRobGeneration.origin env s k n t m ->
 forall p,window env s m t p ->
 SpecAligned.agreement env s k i x p.
Definition eliminated env s k i x :=
 StqWrite.cut (GprOrigin.source s k i) 132 1=1 /\
 RobHistory.redirects env s k /\ (bitSlice x 15 20<>0 -> MoveProtected.discipline s k) /\ aligned env s k i x.
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (k:nat).
Let prev:=fst (s k).
Let i:=Slots.slot (env (S k)).
Let x:=fetch env s k i.
Hypothesis L:DutTrace.legal start env s (S k).
Hypothesis E:Priority.event (env k) (env (S k)) prev i.
Hypothesis C:Arithmetic.normal env s k i.
Theorem derive : AddProducer.encoding x ->
 eliminated env s k i x -> AddMove.alias s k i x.
Proof.
 intros [Op F] (El & R & D & A).
 apply (MoveRename.alias _ _ _ _ _ _ L E).
 split;[exact R|]. split.
 2:{ destruct (Z.eq_dec (bitSlice x 15 20) 0) as [Z|Z].
     - unfold AddMove.version. rewrite Z. intros N. exfalso. apply N. reflexivity.
     - exact (MoveProtected.stable _ _ _ _ _ _ L (Arithmetic.active _ _ _ _ L E) (D Z)). }
 intros t m O.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (WbRobGeneration.held _ _ _ _ _ _ O) as [T [N _]].
 pose proof (proj1 (proj1 (WbRobGeneration.packet _ _ _ _ _ _ _ P O))) as Last.
 pose proof (proj1 (proj1 (proj2 O))) as M.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 destruct (Arithmetic.facts _ _ _ _ L E C) as (_ & _ & _ & X).
 pose proof (StqFastTypeNormal.clear _ _ _ _ _ L I E (proj1 C)) as Z.
 destruct C as (_ & _ & _ & _ & _ & _ & _ & K).
 pose proof (eq_trans (eq_sym (GprOriginCommit.dispatched _ _ _ _ _ L I E K)) X) as J.
 change (GprOriginMatch.insn (GprOrigin.source s k i)=x) in J.
 assert (NZ:GprOrigin.source s k i<>0).
 { intro B. rewrite B in J. rewrite <-J in Op. change (0=19) in Op. discriminate Op. }
 pose proof (GprLastOp.allocated _ _ _ _ _ _ _ P N (conj Last (proj2 O)) NZ) as H.
 change (GprOrigin.source s k i=word (fst (s t)) (MatchDecodeBus.in_key m)) in H.
 change (StqWrite.cut (GprOrigin.source s k i) 8 1=0) in Z.
 rewrite H in El,J,Z.
 pose proof (prefix _ _ _ _ t P ltac:(lia)) as U.
 destruct (MoveLatch.trace _ _ _ _ _ U M El) as (p & W & B & Fault).
 pose proof (SpecAligned.reduce start env s k i x p P (proj1 (proj2 E)) R ltac:(pose proof (proj1 W);lia) (A t m O p W)) as Map. destruct W as (Y & V & Take & Move & Hold).
 pose proof (prefix _ _ _ _ (S p) U Y) as YL.
 assert (G:StateNextInput.disabled (fst (s (S p))) m=false).
 { apply (enabled _ _ _ _ _ YL M).
   - rewrite <-B;exact (eq_trans (f_equal (fun z=>z mod 128) J) Op).
   - rewrite <-Fault;exact Z. }
 assert (Key:MoveSample.key_at (fst (s p)) m=bitSlice x 15 20).
 { rewrite <- (MoveLatch.bits _ _ _ _ _ YL M).
   pose proof (MoveFlow.decoded_ok _ _ _ _ _ YL M) as Q.
   rewrite <-B,<-Fault in Q.
   change (fst (fst (MatchLatch.packet (word (fst (s t)) (MatchDecodeBus.in_key m))))=x) in J.
   rewrite J in Q. exact (Q Op Z). }
 exists (S p). split.
 - split;[lia|]. exact (conj V (conj Take (conj G Hold))).
 - split;[exact Move|]. rewrite (MoveSample.lookup _ _ _ _ _ YL M).
   + rewrite Key. exact (SpecLast.sound start env s (bitSlice x 15 20) p (snd (AddMove.version prev k i x)) YL (bitSlice_bounds 15 20 x) (SpecLink.sound start env s k i x p L E R Map)).
   + rewrite Key. assert (B0:0<=bitSlice x 15 20<32) by exact (bitSlice_bounds 15 20 x). lia.
Qed.
End Trace.
End MoveHistory.
