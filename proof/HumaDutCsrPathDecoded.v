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

From Huma Require Import HumaDutLoadHistory HumaDutStqFastTypeFlow HumaDutPc HumaDutCsrPathId HumaDutCsrPathFlow HumaDutCsrPathRaw HumaDutCsrPathField HumaDutCsrNormalImmediate HumaDutNpcDeepFormats HumaDutNpcDeepDecode HumaDutNpcDeepPins.
From Huma Require Import HumaDutPipelineDut.
Import PipelineDut.
Module CsrPathDecoded.
Import MatchPipe MatchDecodeBus MatchExtract CsrPathFlow.
Module Fault := StqFastTypeFault.
Definition intended x e:=match e with
 | Kind=>7 |Fn3=>LoadHistory.funct3 x |Imm=>bitSlice x 15 20
 | Mode=>Z.b2z (4<=?LoadHistory.funct3 x) |Addr=>bitSlice x 20 32 end.
Definition safe e x f k v := CsrPathField.kind x -> f=0 -> k=7 -> v=intended x e.
Lemma raw_ok d st i e : observed d st -> (i<8)%nat ->
 safe e (fst (fst (queued st i))) (slice st (Loc (queue_key i) 10) 1)
   (slice st (single (raw Kind i)) 5) (slice st (single (raw e i)) (length e)).
Proof.
 intros H I T V K. destruct (CsrNormalImmediate.instruction _ T) as [Op F].
 destruct (GprLastNormal.ids _ I) as [Q P].
 set (r:=StqFastTypePins.port i) in *. set (q:=StqFastTypeTree.queue r) in *.
 change (cut (bitSlice (word st (queue_key i)) 11 (11+32)) 0 7=115) in Op.
 change (CsrNormalImmediate.kind (cut (bitSlice (word st (queue_key i)) 11 (11+32)) 12 3)) in F.
 change (cut (word st (queue_key i)) 10 1=0) in V.
 rewrite <-Q,(nested _ 11 32 0 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) in Op.
 rewrite <-Q,(nested _ 11 32 12 3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) in F.
 rewrite <-Q in V.
 change (StqWrite.cut (word st (StqFastTypeFlow.raw i)) 0 5=7) in K.
 rewrite <-P,StqWrite.cut_zero in K by lia.
 destruct (StqFastTypePins.each _ I) as (_&_&_&D&_).
 pose proof (proj1 (PhysicalPc.get d st H _ _ _ _ (width_of _ _ _ D))) as L.
 fold r in L. rewrite (Z.mod_small _ _ L) in K.
 destruct (CsrPathRaw.fields _ _ _ H I Op (proj2 (Z.eqb_eq _ _) V) K) as [U C].
 destruct (CsrPathId.fields _ _ _ H I Op (proj2 (Z.eqb_eq _ _) V) F) as [Y M].
 fold r q in U,C,Y,M.
 change (StqWrite.cut (word st (raw e i)) 0 (length e)=intended (cut (word st (queue_key i)) 11 32) e).
 rewrite <-Q,StqWrite.cut_zero by (destruct e;cbn [length];lia).
 set (x:=cut (word st (id q)) 11 32).
 assert (P3:pick st 3 (t q 43 23)=LoadHistory.funct3 x).
 { symmetry. exact (nested (word st (id q)) 11 32 12 3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). }
 rewrite P3 in C,M.
 assert (R:word st (raw e i)=intended x e).
 { destruct e;[cbn [raw];rewrite <-P;exact K|exact C|exact U|exact M|].
   cbn [raw intended]. rewrite Y. symmetry.
   exact (nested (word st (id q)) 11 32 20 12 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). }
 rewrite R. apply Z.mod_small. destruct e;cbn [intended length].
 - lia.
 - exact (bitSlice_bounds 12 15 x).
 - pose proof (bitSlice_bounds 15 20 x) as B. change (0<=bitSlice x 15 20<32) in B. lia.
 - destruct (4<=?LoadHistory.funct3 x);cbn;lia.
 - exact (bitSlice_bounds 20 32 x).
Qed.
Lemma zero e : safe e 0 0 0 0.
Proof. intros _ _ X. discriminate. Qed.
Lemma decoded_ok start env s j i e : DutTrace.legal start env s (S j) -> (i<8)%nat ->
 let st:=fst (s (S j)) in safe e (fst (fst (decoded st i))) (Fault.db st i) (db Kind st i) (db e st i).
Proof.
 intros L I. cbv zeta. pipeline_stage j L k Prev take_decode.
   rewrite (latchD _ _ _ _ _ e L I),(latchD _ _ _ _ _ Kind L I),(Fault.latchD _ _ _ _ _ L I);
   pose proof (MatchPipeEdge.decode _ _ _ _ _ L I) as U;unfold MatchReplay.at_cycle in U;rewrite U.
 pipeline_cases Prev j Hold zero.
 - pose proof (DutEdge.previous _ _ _ _ L) as P.
   destruct (Frame.at_edge _ _ _ _ P) as [d H]. exact (raw_ok _ _ _ _ H I).
 - exact (Hold eq_refl).
Qed.
Lemma sent start env s j i e : DutTrace.legal start env s j -> (i<8)%nat ->
 let z:=word (fst (s j)) (in_key i) in safe e (GprOriginMatch.insn z) (cut z 8 1) (cut z 109 5) (cut z (rpos e) (length e)).
Proof.
 intros L I. change (safe e (fst (fst (MatchLatch.packet (word (fst (s j)) (in_key i))))) (Fault.wb (fst (s j)) i) (wb Kind (fst (s j)) i) (wb e (fst (s j)) i)).
 pipeline_stage j L k Prev take_rename.
   rewrite (input_rename _ _ _ _ _ L I),(dispatch _ _ _ _ _ e L I),(dispatch _ _ _ _ _ Kind L I),(Fault.dispatch _ _ _ _ _ L I).
 pipeline_cases Prev j Hold zero.
 - exact (decoded_ok _ _ _ _ _ _ L I).
 - specialize (Hold eq_refl).
   rewrite (latchR _ _ _ _ _ e L I),(latchR _ _ _ _ _ Kind L I),(Fault.latchR _ _ _ _ _ L I).
   match goal with |- safe _ _ ?f ?k ?v => change (safe e (fst (fst (renamed (MatchReplay.at_cycle s (S j)) i))) f k v) end.
   rewrite (MatchPipeEdge.rename _ _ _ _ _ L I). exact Hold.
Qed.
End CsrPathDecoded.
