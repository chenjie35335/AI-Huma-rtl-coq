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
From Huma Require Import HumaDutGprLast HumaDutStatusBits HumaDutExAlu HumaDutExAluGpr HumaDutExAluDecode HumaDutExAluDecodeBus HumaDutExAluCore.
From Huma Require Import HumaDutExAluRows0 HumaDutExAluUnit0 HumaDutExAluPath0 HumaDutExAluDecoder0.
From Huma Require Import HumaDutExAluRows1 HumaDutExAluUnit1 HumaDutExAluPath1 HumaDutExAluDecoder1.
From Huma Require Import HumaDutExAluRows2 HumaDutExAluUnit2 HumaDutExAluPath2 HumaDutExAluDecoder2.
From Huma Require Import HumaDutExAluRows3 HumaDutExAluUnit3 HumaDutExAluPath3 HumaDutExAluDecoder3.
From Huma Require Import HumaDutExAluRows4 HumaDutExAluUnit4 HumaDutExAluPath4 HumaDutExAluDecoder4.
From Huma Require Import HumaDutExAluRows5 HumaDutExAluUnit5 HumaDutExAluPath5 HumaDutExAluDecoder5.
From Huma Require Import HumaDutExImmediate HumaDutGprLastAlu HumaDutExAluLogic HumaDutExAluTree
 HumaDutExAluControl0 HumaDutExAluControl1 HumaDutExAluControl2 HumaDutExAluControl3 HumaDutExAluControl4 HumaDutExAluControl5.
From Huma Require Import HumaDutShiftTree HumaDutShiftRef HumaDutShiftCert0 HumaDutShiftCert1 HumaDutShiftCert2 HumaDutShiftCert3 HumaDutShiftCert4 HumaDutShiftCert5 HumaDutExAlu.
Module ShiftExecution.
Import GprLast WbRobNonzero WbRobTransition WbRobRetained.
Inductive execution (st:State) (c:ShiftRef.kind) (x y:Z) : Z -> Prop :=
| unit0 : flag st 52753=true -> flag st 56672=false -> 
  ShiftTree.issued st u0 (L 327209 118 339) c x y -> execution st c x y 53437
| unit1 : flag st 52804=true -> flag st 56811=false -> 
  ShiftTree.issued st u1 (L 326604 118 345) c x y -> execution st c x y 53440
| unit2 : flag st 52840=true -> flag st 56756=false -> 
  ShiftTree.issued st u2 (L 326306 118 352) c x y -> execution st c x y 53444
| unit3 : flag st 52877=true -> flag st 56890=false -> 
  ShiftTree.issued st u3 (L 325840 118 358) c x y -> execution st c x y 53447
| unit4 : flag st 52898=true -> 
  ShiftTree.issued st u4 (L 325390 118 364) c x y -> execution st c x y 53451
| unit5 : flag st 52919=true -> 
  ShiftTree.issued st u5 (L 325057 118 370) c x y -> execution st c x y 53454.
Lemma result d st c x y j : observed d st -> Bus.routed d st ->
 execution st c x y j -> word st j=ShiftRef.result c x y.
Proof.
 intros H I E. destruct E as [M N D|M N D|M N D|M N D|M D|M D].
 - rewrite (proj1 (path0 _ _ H M N)).
   exact (ShiftTree.driven _ _ _ _ _ _ _ _ _ _ _ H I circuit0 ExAluControl0.checked shift_checked0 shift_out0 D).
 - rewrite (proj1 (path1 _ _ H M N)).
   exact (ShiftTree.driven _ _ _ _ _ _ _ _ _ _ _ H I circuit1 ExAluControl1.checked shift_checked1 shift_out1 D).
 - rewrite (proj1 (path2 _ _ H M N)).
   exact (ShiftTree.driven _ _ _ _ _ _ _ _ _ _ _ H I circuit2 ExAluControl2.checked shift_checked2 shift_out2 D).
 - rewrite (proj1 (path3 _ _ H M N)).
   exact (ShiftTree.driven _ _ _ _ _ _ _ _ _ _ _ H I circuit3 ExAluControl3.checked shift_checked3 shift_out3 D).
 - rewrite (proj1 (path4 _ _ H M)).
   exact (ShiftTree.driven _ _ _ _ _ _ _ _ _ _ _ H I circuit4 ExAluControl4.checked shift_checked4 shift_out4 D).
 - rewrite (proj1 (path5 _ _ H M)).
   exact (ShiftTree.driven _ _ _ _ _ _ _ _ _ _ _ H I circuit5 ExAluControl5.checked shift_checked5 shift_out5 D).
Qed.
Definition selected st a c x y :=
 forall l r, In (l,r) (List.combine ArbIssue.lanes ArbExec.routes) ->
 ArbResults.hit st a l r=true -> execution st c x y (id (ArbExec.result r)).
Lemma value d st a c x y : observed d st -> Bus.routed d st ->
  ArbResults.results st a<>[] -> selected st a c x y ->
  fold_right Z.lor 0 (ArbResults.results st a) = ShiftRef.result c x y.
Proof.
  intros H I N S. apply GprLastAlu.merge;[exact N|]. intros z Z.
  destruct (WbRobExclusive.from_lane st a ArbIssue.lanes ArbExec.routes z Z) as (l & r & M & T & ->).
  rewrite <- (ArbInteger.selected _ _ H r),<- (ArbExec.path _ _ _ _ H (GprLastAlu.linked _ _ _ _ ArbExec.routes_checked M)).
  exact (result _ _ _ _ _ _ H I (S _ _ M T)).
Qed.
Definition data (s:nat->IFF) k i c x y :=
  let prev:=fst (s k) in let st:=fst (s (S k)) in
  let a:=Prf.preg prev i in let n:=RobPhysical.index prev i in
  a<>0 /\ (forall t m, allocated_lane s k n t m -> delivery s k n a t m) /\
  forall t m p j, allocated_lane s k n t m -> (S (S t)<=p<=j)%nat -> clears s p n ->
    last s a k j -> recorded_tag (fst (s j)) n=a ->
    selected (fst (s j)) a c x y.
Lemma result_at start env s k i c x y :
  DutTrace.legal start env s (S k) ->
  let prev:=fst (s k) in let st:=fst (s (S k)) in
  Priority.event (env k) (env (S k)) prev i ->
  CsrIrq.taken prev=false -> data s k i c x y ->
  ArbReplay.read s k i = ShiftRef.result c x y.
Proof.
  intros L prev st E R [NZ [D G]].
  destruct (final _ _ _ _ _ L E R NZ D) as (t & m & p & j & A & P & C & J & T & X).
  rewrite X. destruct (ExAluGpr.inputs _ _ _ _ (prefix _ _ _ _ j (DutEdge.previous _ _ _ _ L)
    ltac:(pose proof (proj1 J);lia))) as (d & H & I).
  exact (value _ _ _ _ _ _ H I (proj1 (proj2 J)) (G t m p j A P C J T)).
Qed.
End ShiftExecution.
