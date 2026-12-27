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
From Huma Require Import HumaDutSpecLast HumaDutMoveLatch HumaDutStqFastTypeReplay HumaDutMoveRename.
From Huma Require Import HumaDutGprPositiveFlow HumaDutGprPositiveReplay HumaDutGprPositiveOp HumaDutStateNextFresh.
From Huma Require Import HumaDutSpecMap HumaDutSpecTimeline HumaDutStateNextTimeline HumaDutStateNextStep
 HumaDutStqDataArch HumaDutPrfBank.
Module SpecLink.
Import WbRobRetained StateNextSource StateNextInput StateNextStep.
Definition writer env (s:nat->IFF) k h r p:=
 let n:=RobPhysical.index (fst (s k)) h in
 exists t m q,WbRobGeneration.origin env s k n t m /\
 selected env s m t q /\ (q<=p)%nat /\
 let st:=fst (s q) in
 flag st PhysicalGuard.running=true /\ flag st 89879=false /\ flag st 236994=false /\
 SpecMap.grant st r=Some m /\
 forall u,(q<u<=p)%nat -> SpecTimeline.event env s r u=None.
Lemma forward start env s t m p :
 DutTrace.legal start env s t -> (m<8)%nat ->
 StateNextSource.selected env s m t p ->
 WbRobOwned.rename s t m=SpecTimeline.allocation (fst (s p)) m.
Proof.
 intros L I T. change (fst (packet (fst (s t)) m)=SpecTimeline.allocation (fst (s p)) m).
 induction t as [|t IH];[destruct T as [B _];lia|].
 destruct T as (B & R & A & D & W).
 rewrite (update _ _ _ _ _ L I). destruct (Nat.eq_dec p (S t)) as [->|N].
 - rewrite R,A. unfold StateNextInput.result. rewrite D. reflexivity.
 - destruct (W (S t) ltac:(lia)) as [X Y]. rewrite X,Y,(hold _ _ _ _ _ L I).
   apply (IH (DutEdge.previous _ _ _ _ L)).
   split;[lia|]. refine (conj R (conj A (conj D _))). intros k K. apply W. lia.
Qed.
Lemma same start env s k i h r p:
 DutTrace.legal start env s (S k) ->
 Priority.event (env k) (env (S k)) (fst (s k)) i ->
 RobHistory.redirects env s k -> (h<=i)%nat -> writer env s k h r p ->
 SpecLast.matches env s r p (Prf.preg (fst (s k)) h).
Proof.
 intros L E R H (t&m&q&O&T&B&F&U&V&G&N).
 destruct (WbRobFinal.allocated_tag _ _ _ _ _ L E R h H) as (t'&m'&_&Only&Tag&_).
 destruct (Only _ _ O) as [-> ->]. destruct O as [[K _] [[M _] _]].
 rewrite Tag,(forward _ _ _ _ _ _ (prefix _ _ _ _ t L ltac:(lia)) M T).
 assert (Q:SpecTimeline.event env s r q=Some (SpecTimeline.allocation (fst (s q)) m)).
 { unfold SpecTimeline.event. rewrite F,U,V,G. reflexivity. }
 intros u a A W Z. destruct (Nat.eq_dec q u) as [->|D];[congruence|].
 destruct (lt_dec q u);[specialize (N u ltac:(lia))|specialize (Z q ltac:(lia))];congruence.
Qed.
Definition base env s k r p :=
 match k with O=>False | S j=>SpecLast.matches env s r p (StateNextTimeline.last_tag env s r j) end.
Fixpoint visible env (s:nat->IFF) k i r p:Prop :=
 match i with
 | O=>base env s k r p
 | S h=>if StqDataFold.hit (fst (s k)) h r then writer env s k h r p else visible env s k h r p
 end.
Definition agreement env s k i x p :=
 let r:=bitSlice x 15 20 in
 if r =? 0 then SpecLast.matches env s r p 0 else visible env s k i r p.
Theorem sound start env s k i x p:
 DutTrace.legal start env s (S k) ->
 Priority.event (env k) (env (S k)) (fst (s k)) i ->
 RobHistory.redirects env s k -> agreement env s k i x p ->
 SpecLast.matches env s (bitSlice x 15 20) p (snd (AddMove.version (fst (s k)) k i x)).
Proof.
 intros L E R. unfold agreement,AddMove.version.
 pose proof (bitSlice_bounds 15 20 x) as B. set (r:=bitSlice x 15 20) in *.
 destruct (r =? 0) eqn:Z;[exact (fun H=>H)|]. apply Z.eqb_neq in Z.
 change (0<=r<32) in B.
 assert (H0:(i<=i)%nat) by lia. revert H0. generalize i at 1 3 4. intros n. induction n as [|h IH];intros H.
 - cbn [visible StqDataVersion.version snd]. destruct k as [|k];[contradiction|].
   rewrite (MoveProtected.register _ _ _ _ r (DutEdge.previous _ _ _ _ L) ltac:(lia)). exact (fun A=>A).
 - cbn [visible StqDataVersion.version]. destruct (StqDataFold.hit _ _ _).
   + exact (same _ _ _ _ _ h r p L E R ltac:(lia)).
   + apply IH. lia.
Qed.
End SpecLink.
