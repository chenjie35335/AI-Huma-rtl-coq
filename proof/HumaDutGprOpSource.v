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
From Huma Require Import HumaDutGprPermitTree.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchReplay HumaDutGprPermitEval
 HumaDutMatchPath HumaDutMatchMux HumaDutGprCommit HumaDutWb.
From Huma Require Import HumaDutGprPermitFlow HumaDutGprPermitPins HumaDutGprPermit
 HumaDutMatchRoutes HumaDutGprOriginLink HumaDutReclaim HumaDutArbKill HumaDutCsrIrq.
Import GprPermitTree GprPermitFast GprPermitEval.
From Huma Require Import HumaDutGprPositiveMask.
From Huma Require Import HumaDutGprPositivePins.
From Huma Require Import HumaDutGprPositiveBit.
From Huma Require Import HumaDutGprPositiveOp.
From Huma Require Import HumaDutGprPositiveFields.
From Huma Require Import HumaDutGprPositiveFlow HumaDutStqFastTypeFault.
From Huma Require Import HumaDutGprPositiveReplay HumaDutGprAddr HumaDutRdPlan HumaDutRdLookup
 HumaDutRdDecode HumaDutNoWrite HumaDutUpper HumaDutResultRd HumaDutLoadDecode HumaDutUValue.
From Huma Require Import HumaDutGprPositiveLookup HumaDutGprOriginCommit HumaDutFetchLine
 HumaDutExLoadReplay HumaDutChecker HumaDutCapture0.
From Huma Require Import HumaDutGprPositiveAddress HumaDutStqFastTypePf HumaDutCsrEvent HumaDutGprSplit
 HumaDutGprData HumaDutGprTrace HumaDutRobMask.
From Huma Require Import HumaDutGprPositive HumaDutStqFastTypeRetire HumaDutLdEnable
 HumaDutLdStep HumaDutRdStep HumaDutExDivRoute HumaDutWbRobExplain HumaDutWbRobExecution
 HumaDutWbRobTransition HumaDutWbRobLoadFire HumaDutWbRobFall HumaDutWbRobNonzero
 HumaDutWbRobExclusive HumaDutWbRobPacket HumaDutWbRobCommit HumaDutWbRob
 HumaDutArbIssue HumaDutArbExec HumaDutArbInteger HumaDutArbProducer HumaDutArbKill.
From Huma Require Import HumaDutGprOpFlow HumaDutGprOpTrace HumaDutGprOpSelect HumaDutGprOpMux
 HumaDutGprLastOp HumaDutExAlu HumaDutExAluGpr.
Module GprOpSource.
Import GprOpFlow GprOpTrace MatchDecodeBus GprOpSelect.
Definition tag i := rkey i-1.
Definition enable i := rkey i-3.
Definition alu i := id (result (port i)).
Definition controls st i c a := word st (alu i)=1 /\
 word st (ren Fn3 i)=ExAlu.code c /\ word st (ren Fn7 i)=ExAlu.funct7 c /\
 word st (ren WordOp i)=0 /\ word st (ren SrcImm i)=0 /\ word st (ren SrcPC i)=0 /\
 word st (enable i)=1 /\ word st (tag i)=a.
Lemma metadata i : (i<8)%nat ->
 MatchPipeEdge.r_ff 7 (tag i) i 161 /\ MatchPipeEdge.r_ff 1 (enable i) i 108 /\
 ren Kind i=id (ty (port i)).
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Lemma pin d st after i e :
 observed d st -> DutEdge.updates d st after -> (i<8)%nat ->
 word after (ren e i)=wb e st i.
Proof.
 intros H U I. destruct (layout e i I) as (_&_&_&_&_&_&T).
 pose proof (Capture.capture _ _ _ H U _ _ _ T) as X. destruct e;exact X.
Qed.
Lemma dispatched start env s t m c :
 DutTrace.legal start env s (S t) -> (m<8)%nat ->
 let z:=WbRobOrdinary.packet s t m in let x:=GprOriginMatch.insn z in
 ExAlu.encoding x c -> StqWrite.cut z 8 1=0 -> bitSlice x 7 12<>0 ->
 controls (fst (s (S t))) m c (WbRobOwned.rename s t m).
Proof.
 intros L I z x K F NZ.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (ExAluGpr.inputs _ _ _ _ L) as (a & J & R).
 assert (D:forall e, word (fst (s (S t))) (ren e m)=intended c e).
 { intro e. rewrite (pin _ _ _ _ _ H U I). exact (GprOpTrace.sent _ _ _ _ _ e P I c K F). }
 destruct (metadata _ I) as [T [E Y]].
 pose proof (D Kind) as B. rewrite Y in B.
 pose proof (GprOpMux.select _ _ J _ R (each _ I) B) as A.
 assert (W:GprPositiveOp.writer (x mod 128)) by exact (or_introl (proj1 K)).
 pose proof (proj2 (proj2 (GprPositiveReplay.sent _ _ _ _ _ P I W F))) as V.
 change (StqWrite.cut z 108 1=Z.b2z (negb (bitSlice x 7 12=?0))) in V. rewrite (proj2 (Z.eqb_neq _ _) NZ) in V.
 assert (EN:word (fst (s (S t))) (enable m)=1)
   by exact (eq_trans (Capture.capture _ _ _ H U _ _ _ E) V).
 exact (conj A (conj (D Fn3) (conj (D Fn7) (conj (D WordOp) (conj (D SrcImm)
   (conj (D SrcPC) (conj EN (Capture.capture _ _ _ H U _ _ _ T)))))))).
Qed.
Theorem allocated start env s k i t m c :
 DutTrace.legal start env s (S k) ->
 Priority.event (env k) (env (S k)) (fst (s k)) i ->
 WbRobNonzero.allocated_lane s k (RobPhysical.index (fst (s k)) i) t m ->
 let z:=GprOrigin.source s k i in let x:=GprOriginMatch.insn z in
 LdEnable.trap (fst (s k))=false -> ExAlu.encoding x c -> bitSlice x 7 12<>0 ->
 controls (fst (s (S t))) m c (WbRobOwned.rename s t m).
Proof.
 intros L E A z x T K NZ.
 destruct (RobPhysical.event _ _ _ _ _ L E) as (I & V & _).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 assert (Z:z<>0) by (intro X;pose proof (proj1 K) as O;unfold x in O;rewrite X in O;discriminate).
 pose proof (GprLastOp.allocated _ _ _ _ (RobPhysical.index (fst (s k)) i) _ _ P
    (proj1 (RobPort.coordinates _ _ V I)) A Z) as X.
 pose proof (StqFastTypeRetire.clean _ _ _ _ _ L I E T) as F.
 assert (Y:StqWrite.cut z 8 1=0) by exact (GprPositive.no_fault _ _ _ _ _ P I F).
 change (z=WbRobOrdinary.packet s t m) in X.
 destruct A as [[B _] [[M _] _]].
 refine (dispatched _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S t) P ltac:(lia)) M _ _ _);
   rewrite <- X;assumption.
Qed.
End GprOpSource.
