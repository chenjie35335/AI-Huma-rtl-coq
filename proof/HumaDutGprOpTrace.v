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
From Huma Require Import HumaDutGprOpFlow HumaDutGprOpRaw HumaDutGprOpPins HumaDutGprLastImmRaw HumaDutGprLastImmPins
 HumaDutGprLastNormal HumaDutStqFastTypeTree HumaDutStqFastTypePins HumaDutStqFastTypeEval HumaDutStqFastTypeGate HumaDutExAlu.
From Huma Require Import HumaDutPipelineDut.
Import PipelineDut.
From Huma Require Import HumaDutPipelineTransport.
From Huma Require Import HumaDutPipelineFault.
Module GprOpTrace.
Import MatchPipe MatchDecodeBus MatchExtract GprOpFlow.
Module Fault := StqFastTypeFault.
Definition intended c e:=match e with Kind=>3|Fn3=>ExAlu.code c |Fn7=>ExAlu.funct7 c|_=>0 end.
Definition safe e x f v := forall c, ExAlu.encoding x c -> f=0 -> v=intended c e.
Lemma raw_ok d st i e : observed d st -> (i<8)%nat ->
 safe e (fst (fst (queued st i))) (slice st (Loc (queue_key i) 10) 1)
   (slice st (single (raw e i)) (length e)).
Proof.
  intros H I c [Op [F3 F7]] V.
  destruct (GprLastNormal.ids _ I) as [Q P].
  set (r:=StqFastTypePins.port i) in *. set (q:=StqFastTypeTree.queue r) in *.
  change (cut (word st (queue_key i)) 11 32 mod 2^7=51) in Op.
  rewrite <- Q,<- (StqWrite.cut_zero _ 7 ltac:(lia)) in Op.
  change (cut (bitSlice (word st (id q)) 11 (11+32)) 0 7=51) in Op.
  rewrite (nested _ 11 32 0 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) in Op.
  change (cut (bitSlice (word st (queue_key i)) 11 (11+32)) 12 3=ExAlu.code c) in F3.
  change (cut (bitSlice (word st (queue_key i)) 11 (11+32)) 25 7=ExAlu.funct7 c) in F7.
  rewrite <- Q,(nested _ 11 32 12 3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) in F3.
  rewrite <- Q,(nested _ 11 32 25 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) in F7.
  change (pick st 3 (t q 43 23)=ExAlu.code c) in F3.
  change (pick st 7 (t q 43 36)=ExAlu.funct7 c) in F7.
  assert (N:pick st 7 (t q 43 36)<>1) by (rewrite F7;destruct c;discriminate).
  change (cut (word st (queue_key i)) 10 1=0) in V. rewrite <- Q in V.
  destruct (GprOpRaw.fields _ _ H _ I Op N (proj2 (Z.eqb_eq _ _) V)) as (Ty & Pc & W & X & Y).
  pose proof (proj2 (PhysicalGuard.field _ _ _ _ (GprLastImmRaw.imm _ _ H _ I Op))) as Imm.
  fold r q in X,Y,Ty. rewrite F3 in X. rewrite F7 in Y.
  change (StqWrite.cut (word st (raw e i)) 0 (length e)=intended c e).
  rewrite StqWrite.cut_zero by (destruct e;cbn [length];lia).
  assert (B:word st (raw e i)=intended c e).
  { destruct e;[rewrite P in Ty;exact Ty|exact Pc| |exact W|exact X|exact Y].
    unfold word. cbn [raw]. now rewrite Imm. }
  rewrite B. destruct e,c;reflexivity.
Qed.
Lemma zero e : safe e 0 0 0.
Proof. intros c [X _]. discriminate. Qed.
Lemma sent start env s j i e : DutTrace.legal start env s j -> (i<8)%nat ->
 let z:=word (fst (s j)) (in_key i) in safe e (GprOriginMatch.insn z) (cut z 8 1) (cut z (rpos e) (length e)).
Proof.
 exact (PipelineFault.sent (fun st l=>slice st (single (raw e l)) (length e))
   (db e) (rb e) (wb e) (fun x v f=>safe e x f v) (zero e) (fun d st l=>raw_ok d st l e)
   (fun a b t k l=>latchD a b t k l e)
   (fun a b t k l=>latchR a b t k l e)
   (fun a b t k l=>dispatch a b t k l e) start env s j i).
Qed.
End GprOpTrace.
