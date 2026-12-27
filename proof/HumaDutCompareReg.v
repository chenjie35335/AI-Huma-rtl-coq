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
From Huma Require Import HumaDutReadZero HumaDutCompareExecution HumaDutExCompare HumaDutArb HumaDutExMulWinner HumaDutArbSources.
Module CompareReg.
Import Sequential.
Definition code (c:bool):=if c then 2 else 3.
Definition encoding x c := x mod 128=51 /\ bitSlice x 12 15=code c /\ bitSlice x 25 32=0.
Definition selected (c:bool):=Result.Narrow 1
 (if c then Tap 215240 1 None 826 366 else Tap 215185 1 None 826 364).
Definition pattern c := parts 0
  (parts (parts 0 (code c) 10 3) (parts 0 51 5 7) 13 12) 7 25.
Definition outside r := negb (NoWrite.lit (RdPlan.key r) mod 128 =? 51).
Definition match_r c r := NoWrite.lit (RdPlan.key r) =? pattern c mod 2^32.
Fixpoint find c xs :=
  match xs with
  | [] => False
  | r::tl => if outside r then find c tl else
    NoWrite.kind (RdPlan.key r) = NoWrite.Rtype /\
    (if match_r c r then RdPlan.extra r = [] /\ RdPlan.payload r = selected c else find c tl)
  end.
Lemma found c : find c RdPlan.rows.
Proof. destruct c;vm_compute;repeat constructor. Qed.
Lemma lookup_rows st x c xs : encoding x c -> find c xs ->
  RdLookup.lookup st x xs = Some (selected c).
Proof.
  intros [O [F H]].
  assert (R:bitSlice x 0 7 = 51).
  { rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.div_1_r. exact O. }
  assert (D:RdDecode.pattern x NoWrite.Rtype = pattern c).
  { cbn [RdDecode.pattern]. rewrite F,R,H. reflexivity. }
  induction xs as [|r tl IH];[contradiction|]. cbn [find RdLookup.lookup].
  destruct (outside r) eqn:P.
  - intro T. destruct (RdDecode.matches_word x (RdPlan.key r)) eqn:M;[|exact (IH T)].
    unfold outside in P. rewrite (Upper.opcode _ _ M),O in P. discriminate.
  - intros [K T]. unfold RdDecode.matches_word. rewrite K,D. unfold match_r in T.
    destruct (NoWrite.lit _ =? _);[destruct T as [-> ->];reflexivity|exact (IH T)].
Qed.
Lemma write d st x c pc : observed d st -> encoding x c ->
 UValue.write st x pc=Some (ExCompare.answer c (word st 215200) (word st 215215)).
Proof.
 intros H K. unfold UValue.write,RdLookup.source. rewrite (proj1 K),(lookup_rows st _ _ _ K (found c)).
 destruct (SeqCompare.predicates _ _ H) as (_ & _ & S0 & _ & U & _).
 destruct c.
 - change (Some (word st 215240) = Some (Z.b2z (SeqCompare.signed (SeqCompare.a st) <? SeqCompare.signed (SeqCompare.b st)))).
   unfold word at 1. rewrite (proj2 (PhysicalGuard.field _ _ _ _ S0)). reflexivity.
 - change (Some (word st 215185)=Some (Z.b2z (SeqCompare.a st <? SeqCompare.b st))).
   unfold word at 1. rewrite (proj2 (PhysicalGuard.field _ _ _ _ U)). reflexivity.
Qed.
Definition data s k i c := CompareExecution.data s k i c
 (word (fst (s (S k))) 215200) (word (fst (s (S k))) 215215).
Theorem value start env s k c :
 DutTrace.legal start env s (S k) ->
 let prev:=fst (s k) in let st:=fst (s (S k)) in let i:=Slots.slot (env (S k)) in
 let x:=fetch env s k i in
 Priority.event (env k) (env (S k)) prev i ->
 Arithmetic.normal env s k i -> encoding x c -> data s k i c ->
 Arithmetic.value_ok env s k i.
Proof.
 intros L prev st i x E N Enc W _.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 fold st i prev x. rewrite (write d st x c _ H Enc).
 rewrite <- (ExLoadReplay.on_trace _ _ _ _ i (DutEdge.previous _ _ _ _ L)).
 f_equal. symmetry. exact (CompareExecution.result_at _ _ _ _ _ _ _ _ L E
   (proj1 (proj1 (orb_false_iff _ _) (proj1 N))) W).
Qed.
End CompareReg.

