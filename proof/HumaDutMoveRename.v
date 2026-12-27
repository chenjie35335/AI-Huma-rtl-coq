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
Module MoveRename.
Import StateNextInput StateNextSource MatchDecodeBus WbRobRetained.
Lemma forward start env s t m p :
 DutTrace.legal start env s t -> (m<8)%nat ->
 StateNextSource.selected env s m t p ->
 elim (fst (s p)) m=true ->
 WbRobOwned.rename s t m=bypass (fst (s p)) m.
Proof.
 intros L I T E. change (fst (packet (fst (s t)) m)=bypass (fst (s p)) m).
 induction t as [|t IH];[destruct T as [B _];lia|].
 destruct T as (B & R & A & D & W).
 rewrite (update _ _ _ _ _ L I). destruct (Nat.eq_dec p (S t)) as [->|N].
 - rewrite R,A. unfold StateNextInput.result. rewrite D,E. reflexivity.
 - destruct (W (S t) ltac:(lia)) as [X Y]. rewrite X,Y,(hold _ _ _ _ _ L I).
   apply (IH (DutEdge.previous _ _ _ _ L)).
   split;[lia|]. refine (conj R (conj A (conj D _))). intros k K. apply W. lia.
Qed.
Definition history env (s:nat->IFF) k i x :=
 let prev:=fst (s k) in let v:=AddMove.version prev k i x in
 RobHistory.redirects env s k /\
 (forall t m,WbRobGeneration.origin env s k (RobPhysical.index prev i) t m ->
   exists p,StateNextSource.selected env s m t p /\
    elim (fst (s p)) m=true /\ bypass (fst (s p)) m=snd v) /\
 (snd v<>0 -> fst v<>k -> ArbResults.results (fst (s (Nat.pred k))) (snd v)=[]).
Lemma alias start env s k i x :
 DutTrace.legal start env s (S k) ->
 Priority.event (env k) (env (S k)) (fst (s k)) i ->
 history env s k i x -> AddMove.alias s k i x.
Proof.
 intros L E (R & A & W). split;[|exact W].
 destruct (WbRobFinal.allocated_tag _ _ _ _ _ L E R i (Nat.le_refl i)) as (t & m & O & _ & T & _).
 destruct (A t m O) as (p & J & D & Y).
 destruct O as [[B _] [[I _] _]].
 exact (eq_trans T (eq_trans (forward _ _ _ _ _ _ (prefix _ _ _ _ t L ltac:(lia)) I J D) Y)).
Qed.
End MoveRename.

