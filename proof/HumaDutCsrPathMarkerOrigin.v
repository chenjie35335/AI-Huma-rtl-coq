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
From Huma Require Import HumaDutStqFastTypeAlu HumaDutCsrRoute HumaDutCsrNormalMasks
 HumaDutGprPositiveLookup HumaDutGprOriginCommit HumaDutStqFastTypeNormal
 HumaDutGprOriginMatch HumaDutGprArithmetic HumaDutResultRd
 HumaDutUValue HumaDutExLoadReplay.
From Huma Require Import HumaDutMemAlign HumaDutUpperExecution HumaDutAddImmediate HumaDutArbReplay
 HumaDutNpcNextIndirect HumaDutNpcNextStep HumaDutSeqCompare HumaDutUpper HumaDutRdDecode
 HumaDutRdPlan HumaDutRdLookup HumaDutResult HumaDutResultPath HumaDutExAlu.
From Huma Require Import HumaDutPrf HumaDutWbRobCommit HumaDutArbResults
 HumaDutRs1Rows HumaDutRs1Decode HumaDutReadTree HumaDutReadTree15 HumaDutReadRoute
 HumaDutRead HumaDutReadLanes HumaDutStqDataVersion HumaDutStqDataFold HumaDutReadZero
 HumaDutNpcNextField HumaDutStatusBits.
From Huma Require Import HumaDutStateNextInput HumaDutStateNextSource HumaDutMatchDecodeBus
 HumaDutWbRobFinal HumaDutWbRobGeneration HumaDutWbRobOwned HumaDutWbRobRetained HumaDutRobDoneHistory HumaDutRobDonePhysical.
From Huma Require Import HumaDutMoveFlow HumaDutMoveSample HumaDutMoveTree HumaDutStqFastTypeFault
 HumaDutMatchPipeEdge HumaDutMatchReplay HumaDutMatchLatch HumaDutMatchExtract HumaDutStqWrite
 HumaDutGprOriginMatch HumaDutGprOrigin HumaDutGprLastOp HumaDutWbRobNonzero HumaDutWbRobOrdinary
 HumaDutStqFastTypeNormal HumaDutGprOriginCommit HumaDutRobDonePort HumaDutWbRobSource.
From Huma Require Import HumaDutStateNextFresh HumaDutGprPermitFlow HumaDutGprPositiveFlow HumaDutCsrPathFreeValid HumaDutCsrPathFreeZero HumaDutOriginTag HumaDutGprOriginCert HumaDutWb.
From Huma Require Import HumaDutCsrPathFreeOrigin HumaDutCsrPathFreeReq HumaDutCsrPathAllocation HumaDutCsrPathCommit HumaDutPrf HumaDutRobDoneEnqueue HumaDutRobFlags HumaDutCsrIrq.
From Huma Require Import HumaDutCsrPathOldReplay HumaDutCsrPathOldLaunch HumaDutStateNextRetiredTag.
From Huma Require Import HumaDutRobDoneCursor HumaDutCsrPathFreeRetire HumaDutCsrPathExtraTag HumaDutCsrPathOldMove HumaDutCsrPathOldMaintain
 HumaDutCsrPathOldInduct HumaDutCsrPathWawInduct HumaDutSpecTimeline HumaDutReclaim HumaDutRobMask.
From Huma Require Import HumaDutCsrPathMarkerReplay HumaDutCsrPathFreeClaim HumaDutCsrPathFreeTag
 HumaDutStateNextWindow HumaDutStateNextArray HumaDutStateNextPoolHistory HumaDutStateNextDepth HumaDutExDivTrace.
Module CsrPathMarkerOrigin.
Import WbRobRetained GprOriginCert.
Lemma powered init env s j:DutTrace.legal init env s j -> flag (fst(s j)) PhysicalGuard.running=true ->
 ExDivTrace.rst env j=true.
Proof.
 intros L V. destruct (MatchDecodeBus.reset _ _ _ _ L) as (d&H&R).
 destruct (Retire.reset_path _ _ _ H R) as [_ Q]. unfold flag,word in V. rewrite Q in V.
 change ((Z.b2z (ExDivTrace.rst env j)=?1)=true) in V.
 destruct (ExDivTrace.rst env j);[reflexivity|discriminate].
Qed.
Definition provenance env s j i v p a:=
 exists t m h, WbRobNonzero.allocated_lane s j (RobPhysical.index (fst(s j)) i) t m /\
 CsrPathFreeOrigin.window env s t m p /\ (h<8)%nat /\ CsrPathFreeTag.pick (fst(s p)) m h=true /\
 Z.of_nat h<StateNextDepth.depth (fst(s p))<128 /\ StateNextWindow.address (fst(s p)) h=a /\
 StateNextArray.data (fst(s p)) a=v.
Theorem assigned init env s k i:DutTrace.legal init env s (S k) -> (i<8)%nat ->
 let st:=fst(s(S k)) in CsrPathFreeClaim.alloc st i=true ->
 let v:=Prf.preg st i in
 exists p a q,(0<p<S k)%nat /\ 0<=a<128 /\ provenance env s (S k) i v p a /\
 StateNextPoolHistory.last env s a v p q /\
 forall u,(q<u<S k)%nat -> ExDivTrace.rst env u=true.
Proof.
 intros L I st A v. apply andb_true_iff in A as [Y Fp]. apply negb_true_iff in Fp.
 pose proof (CsrPathMarkerReplay.nonmove _ _ _ _ _ L I Fp) as K.
 destruct (Frame.at_edge _ _ _ _ L) as [d O].
 unfold st,Reclaim.enabled in Y. rewrite (RobFlags.evaluate d _ O _ _ I (RobFlags.checked _ I)),
   (RobMask.mask_bit d _ O _ I) in Y. unfold RobFlags.allowed in Y.
 rewrite !andb_true_iff,!negb_true_iff in Y. destruct Y as [[[[R W] E] N] U].
 apply Z.eqb_eq in W. apply Z.eqb_neq in U.
 assert (F:GprOrigin.get (GprOrigin.source s (S k) i) Permit=1 /\
   GprOrigin.get (GprOrigin.source s (S k) i) Suppress<>1).
 { rewrite <- (GprOrigin.read _ _ _ _ _ Permit L I),<- (GprOrigin.read _ _ _ _ _ Suppress L I).
   exact (conj W U). }
 clear W U. destruct F as [W U].
 set (n:=RobPhysical.index (fst(s (S k))) i).
 assert (B:(n<128)%nat) by exact (proj1 (RobPort.coordinates _ _ (RobCursor.on_trace _ _ _ _ L) I)).
 assert (NZ:GprOrigin.source s (S k) i<>0) by (intro J;rewrite J in W;discriminate).
 destruct (CsrPathAllocation.lifetime _ _ _ _ n L B NZ) as (t&m&A&D).
 pose proof (GprLastOp.allocated _ _ _ _ n t m L B A NZ) as Q.
 change (GprOrigin.source s (S k) i=WbRobOrdinary.packet s t m) in Q.
 rewrite Q in W,U. unfold CsrPathMarkerReplay.marker in K. rewrite Q in K. pose proof (proj1 (proj1 A)) as T.
 pose proof (proj1 (proj1 (proj2 A))) as M.
 pose proof (prefix _ _ _ _ t L ltac:(lia)) as P.
 destruct (CsrPathFreeOrigin.trace _ _ _ _ _ P M (conj W (conj U K))) as (p&B0&Z).
 pose proof B0 as (J&RP&Take&Req&No).
 pose proof (prefix _ _ _ _ p P ltac:(lia)) as LP.
 pose proof (CsrPathFreeReq.activated _ _ _ t m p (prefix _ _ _ _ (S t) L ltac:(lia)) (proj1 (proj2 A)) B0) as Flag.
 destruct (Frame.at_edge _ _ _ _ LP) as [e H].
 destruct (CsrPathFreeValid.granted _ _ _ H M Flag) as (h&G&Y).
 destruct (CsrPathFreeTag.selected _ _ H _ _ M G Y) as [Depth X].
 set (a:=StateNextWindow.address (fst(s p)) h) in *.
 assert (Addr:0<=a<128) by (apply Z.mod_pos_bound;lia).
 assert (Tag:StateNextArray.data (fst(s p)) a=v).
 { unfold v,st. rewrite (OriginTag.physical _ _ _ _ _ L I),Q. exact (eq_trans (eq_sym X) (eq_sym Z)). }
 destruct (StateNextPoolHistory.latest _ _ _ _ _ _ LP (proj1 J) Addr Tag) as (q&V).
 exists p,a,q. split;[lia|]. split;[exact Addr|].
 split;[exists t,m,h;exact (conj A (conj B0 (conj G (conj Y (conj Depth (conj eq_refl Tag))))))|].
 split;[exact V|]. intros u B1. destruct (Nat.lt_trichotomy u p) as [C|[->|C]].
 - exact (proj1 (proj2 (proj2 V) u ltac:(lia))).
 - exact RP.
 - destruct (Nat.le_gt_cases u t) as [D0|D0];[exact (proj1 (No u ltac:(lia)))|].
   exact (powered _ _ _ _ (prefix _ _ _ _ u L ltac:(lia)) (D u ltac:(lia))).
Qed.
End CsrPathMarkerOrigin.
