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
From Huma Require Import HumaDutGprLast HumaDutGprLastAlu HumaDutExAlu HumaDutExAluGpr.
From Huma Require Import HumaDutAddMove HumaDutShiftRef HumaDutShiftProducer HumaDutGprIqDispatch HumaDutArithmetic HumaDutNormalBank HumaDutUpperExecution HumaDutAddProducer HumaDutLogicProducer HumaDutCompareImm HumaDutCompareReg
 HumaDutSequential HumaDutRefinement HumaDutCsrRoute HumaDutCsrNormalMasks HumaDutGprOpIq HumaDutGprIqHistory HumaDutGprIq
 HumaDutExMulRetire HumaDutExMulGpr HumaDutExMulProducer HumaDutExMulResult HumaDutExMulLookup HumaDutStatusBits
 HumaDutExDiv HumaDutExDivRoute HumaDutExDivBus HumaDutExDivFinal HumaDutExDivCommit HumaDutExDivGpr
 HumaDutExDivTrace HumaDutExDivSign HumaDutExDivTrans HumaDutArbResults HumaDivControl.
From Huma Require HumaMul.
Module ArithmeticProducer.
Import Sequential StatusBits ExMulRetire ExMulGpr.
Definition mul0 (env:nat->State) (snapshots:nat->IFF) k := exists j c,
  let st := fst (snapshots j) in let mid := fst (snapshots (S j)) in let after := fst (snapshots (S (S j))) in
  let wb := fst (snapshots (S (S (S j)))) in let tag := field (word st 16304) 158 7 in
  let i := Slots.slot (env (S k)) in let commit := fst (snapshots (S k)) in
 DutTrace.signal (env j) reset_n_id 1 1 /\ DutTrace.signal (env (S j)) reset_n_id 1 1 /\
  flag st 52775 = true /\ field (word st 16304) 0 5 = 14 /\
  field (word st 16304) 114 3 = HumaMul.code c /\ field (word st 16304) 117 1 = 0 /\
  field (word st 16304) 126 1 = 1 /\
  word mid 236944 = 0 /\ flag mid 53563 = false /\ flag after 53563 = false /\
  flag after PhysicalGuard.running = true /\ flag wb PhysicalGuard.running = true /\
  ExMulProducer.unique after tag ExMulResult.lane0 /\
  retained env snapshots (S (S (S j))) k tag /\
  ExMulLookup.encoding (FetchLine.instruction (fst (snapshots k)) i) c /\
  operands commit (word st 333944) (word st 332044).
Definition mul2 (env:nat->State) (snapshots:nat->IFF) k := exists j c,
  let st := fst (snapshots j) in let mid := fst (snapshots (S j)) in let after := fst (snapshots (S (S j))) in
  let wb := fst (snapshots (S (S (S j)))) in let tag := field (word st 16623) 158 7 in
  let i := Slots.slot (env (S k)) in let commit := fst (snapshots (S k)) in
 DutTrace.signal (env j) reset_n_id 1 1 /\ DutTrace.signal (env (S j)) reset_n_id 1 1 /\
  flag st 52847 = true /\ field (word st 16623) 0 5 = 14 /\
  field (word st 16623) 114 3 = HumaMul.code c /\ field (word st 16623) 117 1 = 0 /\
  field (word st 16623) 126 1 = 1 /\
  word mid 236957 = 0 /\ flag mid 53563 = false /\ flag after 53563 = false /\
  flag after PhysicalGuard.running = true /\ flag wb PhysicalGuard.running = true /\
  ExMulProducer.unique after tag ExMulResult.lane2 /\
  retained env snapshots (S (S (S j))) k tag /\
  ExMulLookup.encoding (FetchLine.instruction (fst (snapshots k)) i) c /\
  operands commit (word st 333694) (word st 331898).

Definition division (env:nat->State) (s:nat->IFF) k :=
 let i:=Slots.slot (env (S k)) in
 exists b j u older,
 let z:=ExDivTrace.unit_inst b in let frame:=fst (s j) in
 let tag:=snd (fst (ExDiv.DC.destination u)) in
 ExDivFinal.selected b /\ (0<j)%nat /\ ExDivTrace.log env s z j=u::older /\
 ExDivSign.sel frame (ExDiv.done (ExDivTrans.ctl z))=true /\
 ExDivRoute.permit frame (ExDivTrace.bus_port b)=true /\ snd (ExDiv.DC.destination u)=true /\
 flag (fst (s (S j))) PhysicalGuard.running=true /\
 (List.length (ArbResults.results frame tag)<=1)%nat /\
 retained env s (S j) k tag /\ ExDivCommit.instruction (FetchLine.instruction (fst (s k)) i) u /\
 ExDivFinal.ref_inputs (fst (s (S k))) u.
Definition evidence env s k i :=
 let x:=fetch env s k i in let p:=Capture.prior (fst (s k)) i pc pc_in in
 bitSlice x 7 12<>0 ->
 (Upper.upper x /\ UpperExecution.upper s k i x p) \/
 (AddProducer.encoding x /\ (AddProducer.data s k i x \/
    (bitSlice x 20 32=0 /\ AddMove.alias s k i x))) \/
 (exists c, LogicProducer.encoding x c /\ LogicProducer.data s k i x c) \/
 (exists c, CompareImm.encoding x c /\ CompareImm.data s k i x c) \/
 (exists c, CompareReg.encoding x c /\ CompareReg.data s k i c) \/
 (exists imm c, ShiftRef.encoding x imm c /\ ShiftProducer.data s k i x imm c) \/
 (exists c, ExAlu.encoding x c /\ GprOpIq.dispatch GprIqDispatch.route s k i) \/
 mul0 env s k \/ mul2 env s k \/ division env s k.

Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (k:nat).
Let prev:=fst (s k).
Let st:=fst (s (S k)).
Let i:=Slots.slot (env (S k)).
Hypothesis L:DutTrace.legal start env s (S k).
Hypothesis E:Priority.event (env k) (env (S k)) prev i.
Hypothesis C:Arithmetic.normal env s k i.
Lemma proven n : (69<=n<=70)%nat -> evidence env s k i -> PhysicalEvent.passes st n.
Proof.
 intros N W.
 destruct (Z.eq_dec (bitSlice (fetch env s k i) 7 12) 0) as [Z|Z].
 { refine (Arithmetic.priority _ _ _ _ L E C n ltac:(lia) _).
   intros _ F. contradiction (F Z). }
 destruct (Arithmetic.facts _ _ _ _ L E C) as (D & A & M & R).
 pose proof (proj1 C) as T.
 destruct (W Z) as [[U Q]|[[B [Q|[Zero Alias]]]|[[c [O Q]]|[[c [O Q]]|[[c [O Q]]|[[imm [c [O Q]]]|[[c [O Q]]|[P|[P|P]]]]]]]]].
 - refine (Arithmetic.priority _ _ _ _ L E C n ltac:(lia) _).
   intros _ _. unfold UValue.write. fold i.
   assert (Y:(fetch env s k i mod 128 =? 23) || (fetch env s k i mod 128 =? 55)=true).
   { rewrite orb_true_iff,!Z.eqb_eq. exact U. }
   rewrite Y. f_equal.
   rewrite <- (ExLoadReplay.on_trace _ _ _ _ i (DutEdge.previous _ _ _ _ L)).
   symmetry. exact (UpperExecution.upper_at _ _ _ _ _ _ _ L E (proj1 (proj1 (orb_false_iff _ _) T)) Q).
 - exact (Arithmetic.priority _ _ _ _ L E C n ltac:(lia) (fun _=>AddProducer.value _ _ _ _ L E C B Q)).
 - exact (Arithmetic.priority _ _ _ _ L E C n ltac:(lia) (fun _=>AddMove.value _ _ _ _ L E C B Zero Alias)).
 - exact (Arithmetic.priority _ _ _ _ L E C n ltac:(lia) (fun _=>LogicProducer.value _ _ _ _ c L E C O Q)).
 - exact (Arithmetic.priority _ _ _ _ L E C n ltac:(lia) (fun _=>CompareImm.value _ _ _ _ c L E C O Q)).
 - exact (Arithmetic.priority _ _ _ _ L E C n ltac:(lia) (fun _=>CompareReg.value _ _ _ _ c L E C O Q)).
 - exact (Arithmetic.priority _ _ _ _ L E C n ltac:(lia) (fun _=>ShiftProducer.value _ _ _ _ imm c L E C O Q)).
 - refine (GprIqDispatch.on_trace _ _ _ _ n L ltac:(lia) _).
   intro. refine (conj D (conj T (conj M (ex_intro _ c _)))).
   destruct C as (_ & _ & _ & _ & _ & _ & _ & K).
   fold i in R |- *. rewrite <- (GprOriginCommit.dispatched _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L)) E K),R.
   exact (conj O (fun _=>Q)).
 - destruct P as (j & c & R0 & R1 & I & U & F & B & X & V & Y & J & G & H & Z0 & Z1 & O & Q).
   exact (ExMulGpr.trace0 _ _ _ j k c n L R0 R1 I U F B X V Y J G H Z0 Z1 O Q N).
 - destruct P as (j & c & R0 & R1 & I & U & F & B & X & V & Y & J & G & H & Z0 & Z1 & O & Q).
   exact (ExMulGpr.trace2 _ _ _ j k c n L R0 R1 I U F B X V Y J G H Z0 Z1 O Q N).
 - destruct P as (b & j & u & past & B & J & Log & Done & P & Y & Run & Single & Tag & Inst & Inp).
   exact (ExDivGpr.compare b _ _ _ j k u past n B L J Log Done P Y Run Single Tag Inst Inp N).
Qed.
Theorem priority n : (17<=n<=24 \/ 62<=n<=70)%nat ->
 ((69<=n)%nat -> evidence env s k i) -> PhysicalEvent.passes st n.
Proof.
 intros N D. destruct (le_dec 69 n) as [B|B].
 - exact (proven n ltac:(lia) (D B)).
 - exact (Arithmetic.priority _ _ _ _ L E C n N (fun X=>False_rect _ (B X))).
Qed.
Theorem checker : evidence env s k i ->
 Refinement.translation env s k i ->
 (CsrRoute.terminal st i=true -> CsrNormalMasks.changed (env k) prev=false) ->
 PhysicalChecker.checked st.
Proof.
 intro V. exact (NormalBank.checker _ _ _ _ L E (Arithmetic.common _ _ _ _ L E C)
   (fun n N=>priority n N (fun _=>V))).
Qed.
End Trace.
End ArithmeticProducer.




