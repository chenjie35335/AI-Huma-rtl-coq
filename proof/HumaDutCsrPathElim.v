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
From Huma Require Import HumaDutGprLastElim.
From Huma Require Import HumaDutGprLastElimGate HumaDutGprLastElimFlow HumaDutCsrPathFlow.
Module CsrPathElim.
Import MatchPipe MatchDecodeBus GprPermitTree GprPermitFast WbRobMask GprLastElim.
Fixpoint tests k p :=
 match p with
 | Imm _=>False
 | And _ b rev r u=>
   match u with
   | Imm _=>b=true /\ rev=true /\ Bus.offset r=None /\
     drives (L (Bus.key r) (Bus.page r) (Bus.index r)) 1 (VExprBinOp VBinEq (node k) (RV.lit 5 3))
   | _=>tests k u end
 end.
Definition kind i:=CsrPathFlow.dec CsrPathFlow.Kind i.
Lemma wires i : (i<8)%nat ->
 tests (kind i) (lane i) /\ atwidth (L (kind i) 863 (Z.to_nat (kind i - 256082))) 5.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor|]);lia. Qed.
Section Circuit.
Variables d st : State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma drive p k z :
  GprLastElim.check (cache GprLastElim.ps) k p=true ->
  tests z p -> rd d st z=value 5 7 -> B (id (top p)) false.
Proof.
  induction p as [l|l lb rev r u IH];cbn [GprLastElim.check top tests];[tauto|].
  rewrite !andb_true_iff. intros [[X P] D] T E.
  apply proper_ok in P. unfold proper1,shape in P. rewrite cache_ok in P.
  pose proof (GprPositiveMask.extract _ _ _ _ D) as C.
  destruct u as [m|m b q a j];[|exact (GprLastElimGate.and0 _ _ H _ _ _ _ _ C (IH X T E) P)].
  destruct T as (-> & -> & U & F).
  destruct r as [r s o p n];cbn [Bus.offset Bus.key Bus.page Bus.index] in U,F. subst o.
  assert (Y:B r false).
  { apply (compute _ _ H _ _ _ _ _ _ F). unfold ev,node,RV.resize,RV.cast.
    cbn [evalExpr]. unfold rd in E. rewrite E. reflexivity. }
  cbn [GprLastElim.check] in X. apply andb_true_iff in X.
  pose proof (GprPositiveMask.width _ _ _ (proj2 X)) as W.
  exact (GprLastElimGate.and0 d st H l true false (L r p n)
      (Tap (id m) 1 None (ReadZero.page m) (idx m)) C Y (conj W eq_refl)).
Qed.
End Circuit.
Lemma sent start env s j i : DutTrace.legal start env s j -> (i<8)%nat ->
 let z:=word (fst (s j)) (in_key i) in
 StqWrite.cut z 109 5=7 -> StqWrite.cut z 132 1=0.
Proof.
 intros L I. change (CsrPathFlow.wb CsrPathFlow.Kind (fst (s j)) i=7 ->
   GprLastElimFlow.wb (fst (s j)) i=0).
 revert L. induction j as [|j IH];intro L;
   rewrite (CsrPathFlow.dispatch _ _ _ _ _ _ L I),(GprLastElimFlow.dispatch _ _ _ _ _ L I).
 - rewrite (MatchPipeEdge.begin_reset _ _ _ _ L). discriminate.
 - destruct (powered _);[|discriminate]. destruct (take_rename _).
   + intro K. destruct (Frame.at_edge _ _ _ _ L) as [d H].
     destruct (wires _ I) as [T W].
     destruct (PhysicalPc.get _ _ H _ _ _ _ W) as [V R].
     change (StqWrite.cut (word (fst (s (S j))) (kind i)) 0 5=7) in K.
     cbn [id] in V,R. rewrite StqWrite.cut_zero,(Z.mod_small _ _ V) in K by lia. rewrite K in R.
     pose proof (drive _ _ H _ _ _ (GprLastElim.pins _ I) T R) as F.
     pose proof (proj2 (PhysicalGuard.field _ _ _ _ F)) as Q.
     change (StqWrite.cut (word (fst (s (S j))) (id (top (lane i)))) 0 1=0).
     unfold word. rewrite Q. reflexivity.
   + rewrite (CsrPathFlow.latchR _ _ _ _ _ _ L I),(GprLastElimFlow.latchR _ _ _ _ _ L I).
     exact (IH (DutEdge.previous _ _ _ _ L)).
Qed.
End CsrPathElim.
