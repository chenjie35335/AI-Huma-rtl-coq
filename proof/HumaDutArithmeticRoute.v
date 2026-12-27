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
From Huma Require Import HumaDutShiftRef HumaDutShiftProducer HumaDutGprIqDispatch HumaDutArithmetic HumaDutNormalBank HumaDutUpperExecution HumaDutAddProducer HumaDutLogicProducer HumaDutCompareImm HumaDutCompareReg
 HumaDutSequential HumaDutRefinement HumaDutCsrRoute HumaDutCsrNormalMasks HumaDutGprOpIq HumaDutGprIqHistory HumaDutGprIq
 HumaDutExMulRetire HumaDutExMulGpr HumaDutExMulProducer HumaDutExMulResult HumaDutExMulLookup HumaDutStatusBits
 HumaDutExDiv HumaDutExDivRoute HumaDutExDivBus HumaDutExDivFinal HumaDutExDivCommit HumaDutExDivGpr
 HumaDutExDivTrace HumaDutExDivSign HumaDutExDivTrans HumaDutArbResults HumaDivControl.
From Huma Require HumaMul.
From Huma Require Import HumaDutMoveHistory HumaDutAddMove HumaDutArithmeticProducer.
From Huma Require Import HumaDutCompareExecution HumaDutShiftExecution HumaDutArithmeticMask.
From Huma Require Import HumaDutMoveRoute HumaDutLogicExecution HumaDutNpcNextIndirect.
From Huma Require Import HumaDutOriginTag.
From Huma Require Import HumaDutSharedIssue.
Module ArithmeticRoute.
Import Sequential ArithmeticProducer.
Inductive op :=
 | U | AddI | Logic (c:ExAlu.kind) | Cmp (imm signed:bool)
 | Shift (imm:bool) (c:ShiftRef.kind) | Reg (c:ExAlu.kind) | Mul | Div.
Definition decode o f g :=
 if o =? 51 then
   if g =? 1 then if f <? 4 then Mul else Div else
   match f with
   | 0 => Reg (if g =? 32 then ExAlu.SUB else ExAlu.ADD)
   | 1 => Shift false ShiftRef.SLL
   | 2 => Cmp false true | 3 => Cmp false false
   | 4 => Reg ExAlu.XOR
   | 5 => Shift false (if g =? 32 then ShiftRef.SRA else ShiftRef.SRL)
   | 6 => Reg ExAlu.OR | _ => Reg ExAlu.AND end
 else if o =? 19 then
   match f with
   | 0 => AddI | 1 => Shift true ShiftRef.SLL
   | 2 => Cmp true true | 3 => Cmp true false
   | 4 => Logic ExAlu.XOR
   | 5 => Shift true (if g =? 32 then ShiftRef.SRA else ShiftRef.SRL)
   | 6 => Logic ExAlu.OR | _ => Logic ExAlu.AND end
 else U.
Definition select x:=decode (x mod 128) (bitSlice x 12 15) (bitSlice x 25 32).
Definition matches x a := match a with
 | U => Upper.upper x | AddI => AddProducer.encoding x
 | Logic c => LogicProducer.encoding x c
 | Cmp true c => CompareImm.encoding x c
 | Cmp false c => CompareReg.encoding x c
 | Shift b c => ShiftRef.encoding x b c
 | Reg c => ExAlu.encoding x c
 | Mul => exists c, ExMulLookup.encoding x c
 | Div => x mod 128=51 /\ bitSlice x 25 32=1 /\ 4<=bitSlice x 12 15<8
 end.
Theorem total x : GprPositiveLookup.encoding x -> matches x (select x).
Proof.
 unfold GprPositiveLookup.encoding,GprPositiveLookup.legal,select.
 assert (F:0<=bitSlice x 12 15<8) by exact (bitSlice_bounds 12 15 x).
 intros [A|[A|[[A [B|[B|[B C]]]]|[A [[C D]|[B|[B C]]]]]]];
   rewrite A; try rewrite B.
 { change (Upper.upper x). left. exact A. }
 { change (Upper.upper x). right. exact A. }
 all: assert (R:bitSlice x 12 15=0 \/ bitSlice x 12 15=1 \/ bitSlice x 12 15=2 \/
    bitSlice x 12 15=3 \/ bitSlice x 12 15=4 \/ bitSlice x 12 15=5 \/
    bitSlice x 12 15=6 \/ bitSlice x 12 15=7) by lia;
    destruct R as [V|[V|[V|[V|[V|[V|[V|V]]]]]]]; try congruence; try rewrite V;
    cbn [decode matches Z.eqb Z.ltb Pos.eqb Z.compare Pos.compare Pos.compare_cont];
    try match goal with
    | |- ex _ => first [solve [exists HumaMul.MUL; repeat split; assumption]
      |solve [exists HumaMul.MULH; repeat split; assumption]
      |solve [exists HumaMul.MULHSU; repeat split; assumption]
      |solve [exists HumaMul.MULHU; repeat split; assumption]] end;
    repeat split; try assumption; try reflexivity; try lia.
Qed.
Definition through (accept:(State->Z->Prop)->Prop) env s k i a :=
 let x:=fetch env s k i in let p:=Capture.prior (fst (s k)) i pc pc_in in
 match a with
 | U => accept (fun st a=>
     UpperExecution.selected st a (x mod 128 =? 23) (if x mod 128 =? 23 then p else 0) (Upper.uimm x))
 | AddI => MoveRoute.needed env s k i x
 | Logic c => accept (fun st a=>
     LogicExecution.selected st a c (word (fst (s (S k))) 215200) (NpcNextIndirect.immediate x))
 | Cmp true c => accept (fun st a=>
     CompareExecution.selected st a c (word (fst (s (S k))) 215200) (NpcNextIndirect.immediate x))
 | Cmp false c => accept (fun st a =>
     CompareExecution.selected st a c (word (fst (s (S k))) 215200) (word (fst (s (S k))) 215215))
 | Shift true c => accept (fun st a=>
     ShiftExecution.selected st a c (word (fst (s (S k))) 215200)
       (ShiftProducer.count (fst (s (S k))) x true))
 | Shift false c => accept (fun st a =>
     ShiftExecution.selected st a c (word (fst (s (S k))) 215200)
       (ShiftProducer.count (fst (s (S k))) x false))
 | Reg _ => GprOpIq.dispatch GprIqDispatch.route s k i
 | Mul => mul0 env s k \/ mul2 env s k
 | Div => division env s k
 end.
Definition needed env s k i := through (ArithmeticMask.data s k i) env s k i.
Lemma lift (accept:(State->Z->Prop)->Prop) env s k i a :
 (forall test,accept test -> ArithmeticMask.data s k i test) ->
 through accept env s k i a -> needed env s k i a.
Proof.
 intro C. destruct a as [| |c|[] c|[] c|c| |];[exact (C _)|exact (fun H=>H)|exact (C _)|exact (C _)|exact (C _)|exact (C _)|exact (C _)|exact (fun H=>H)|exact (fun H=>H)|exact (fun H=>H)].
Qed.
Definition delivery env s k i :=
 let x:=fetch env s k i in
 bitSlice x 7 12<>0 -> needed env s k i (select x).
(* A physical write tag witnesses a nonempty allocation packet. For a
   suppressed ADDI the existing redirect invariant supplies the witness. *)
Lemma tagged env s k j a : ExMulRetire.retained env s j k a ->
 Prf.preg (fst (s k)) (Slots.slot (env (S k)))<>0.
Proof. intros (_ & N & -> & _). exact N. Qed.
Lemma origin start env s k :
 DutTrace.legal start env s (S k) ->
 let i:=Slots.slot (env (S k)) in
 Priority.event (env k) (env (S k)) (fst (s k)) i ->
 delivery env s k i ->
 (bitSlice (fetch env s k i) 7 12=0 -> GprOriginCommit.consistent env s k i) ->
 GprOriginCommit.consistent env s k i.
Proof.
 intros L i E W Z. destruct (Z.eq_dec (bitSlice (fetch env s k i) 7 12) 0) as [R|N];[exact (Z R)|].
 pose proof (OriginTag.consistent _ _ _ _ _ L (proj1 (Slots.on_trace _ _ _ _ L)) E) as P.
 specialize (W N). destruct (select (fetch env s k i)) as [| |c|[] c|[] c|c| |];
   cbn [needed through] in W.
 1,3-8: exact (P (proj1 W)).
 - unfold MoveRoute.needed in W. destruct (MoveRoute.marker s k i =? 1) eqn:M;[|exact (P (proj1 W))].
   right. exact (RobHistory.valid_redirect _ _ _ _ (SharedIssue.redirects _ _ _ _ (DutEdge.previous _ _ _ _ L) (proj1 W))).
 - apply P. destruct W as [(j & c & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _)|(j & c & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _)];
     exact (tagged _ _ _ _ _ H).
 - apply P. destruct W as (b & j & u & older & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
   exact (tagged _ _ _ _ _ H).
Qed.
Lemma evidence_at start env s k :
 DutTrace.legal start env s (S k) ->
 let i:=Slots.slot (env (S k)) in
 Priority.event (env k) (env (S k)) (fst (s k)) i ->
 Arithmetic.normal env s k i -> delivery env s k i -> evidence env s k i.
Proof.
 intros L i E C W N. specialize (W N).
 pose proof (ArithmeticMask.derive _ _ _ _ L E C) as Wait.
 pose proof C as Normal. destruct C as (_ & _ & _ & _ & _ & Enc & _). fold i in Enc,Wait.
 pose proof (total _ Enc) as R.
 destruct (select (fetch env s k i)) as [| |c|[] c|[] c|c| |].
 - left. split;[exact R|]. destruct W as (NZ&G&V).
   pose proof (MoveRoute.upper_mask _ _ _ _ L E Normal R) as T.
   exact (conj NZ (conj (fun t m A=>conj (T t m A) (G t m A)) V)).
 - right. left. split;[exact R|].
   exact (MoveRoute.evidence _ _ _ _ L E Normal R W).
 - do 2 right. left. exists c. split;[exact R|].
   destruct W as (NZ&G&V).
   assert (F:bitSlice (fetch env s k i) 12 15<>0).
   { rewrite (proj1 (proj2 R)). pose proof (proj2 (proj2 R)) as B. destruct c;discriminate. }
   pose proof (MoveRoute.regular_mask _ _ _ _ L E Normal (proj1 R) F) as T.
   split;[exact (proj2 (proj2 R))|]. exact (conj NZ (conj (fun t m A=>conj (T t m A) (G t m A)) V)).
 - do 3 right. left. exists c. split;[exact R|].
   destruct W as (NZ&G&V).
   assert (F:bitSlice (fetch env s k i) 12 15<>0).
   { rewrite (proj2 R). destruct c;discriminate. }
   pose proof (MoveRoute.regular_mask _ _ _ _ L E Normal (proj1 R) F) as T.
   exact (conj NZ (conj (fun t m A=>conj (T t m A) (G t m A)) V)).
 - do 4 right. left. exists c. destruct W as [NZ [G V]].
   exact (conj R (conj NZ (conj (fun t m A=>conj (Wait (proj1 R) t m A) (G t m A)) V))).
 - do 5 right. left. exists true,c. split;[exact R|].
   destruct W as (NZ&G&V).
   assert (F:bitSlice (fetch env s k i) 12 15<>0).
   { rewrite (proj1 (proj2 R)). destruct c;discriminate. }
   pose proof (MoveRoute.regular_mask _ _ _ _ L E Normal (proj1 R) F) as T.
   exact (conj NZ (conj (fun t m A=>conj (T t m A) (G t m A)) V)).
 - do 5 right. left. exists false,c. destruct W as [NZ [G V]].
   exact (conj R (conj NZ (conj (fun t m A=>conj (Wait (proj1 R) t m A) (G t m A)) V))).
 - do 6 right. left. exists c. exact (conj R W).
 - do 7 right. destruct W as [W|W];[left|right;left];exact W.
 - do 9 right. exact W.
Qed.
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (k:nat).
Let prev:=fst (s k).
Let st:=fst (s (S k)).
Let i:=Slots.slot (env (S k)).
Hypothesis L:DutTrace.legal start env s (S k).
Hypothesis E:Priority.event (env k) (env (S k)) prev i.
Hypothesis C:Arithmetic.normal env s k i.
Theorem priority n : (17<=n<=24 \/ 62<=n<=70)%nat ->
 ((69<=n)%nat -> delivery env s k i) -> PhysicalEvent.passes st n.
Proof.
 intros R D. exact (ArithmeticProducer.priority _ _ _ _ L E C n R
   (fun N=>evidence_at _ _ _ _ L E C (D N))).
Qed.
Theorem checker : delivery env s k i ->
 Refinement.translation env s k i ->
 (CsrRoute.terminal st i=true -> CsrNormalMasks.changed (env k) prev=false) ->
 PhysicalChecker.checked st.
Proof.
 intro W. exact (ArithmeticProducer.checker _ _ _ _ L E C
    (evidence_at _ _ _ _ L E C W)).
Qed.
End Trace.
End ArithmeticRoute.
