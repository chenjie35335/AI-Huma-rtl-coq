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
From Huma Require Import HumaDutStqFastTypeAlu  HumaDutCsrRoute HumaDutCsrNormalMasks
 HumaDutGprPositiveLookup HumaDutGprOriginCommit HumaDutStqFastTypeNormal
 HumaDutGprOriginMatch  HumaDutGprArithmetic HumaDutResultRd
 HumaDutUValue HumaDutExLoadReplay.
From Huma Require Import HumaDutMemAlign  HumaDutUpperExecution HumaDutArbReplay
 HumaDutNpcNextIndirect HumaDutNpcNextStep HumaDutSeqCompare HumaDutUpper HumaDutRdDecode
 HumaDutRdPlan HumaDutRdLookup HumaDutResult HumaDutResultPath HumaDutExAlu.
From Huma Require Import HumaDutReadZero HumaDutCompareExecution HumaDutExCompare HumaDutArb HumaDutExMulWinner HumaDutArbSources.
From Huma Require Import HumaDutShiftRef.
Module ShiftLookup.
Import ShiftRef.
Definition pattern (imm:bool) c := parts (top c)
  (parts (parts 0 (code c) 10 3) (parts 0 (if imm then 19 else 51) 5 7) 13 12) 7 25.
Definition outside (imm:bool) r := negb (NoWrite.lit (RdPlan.key r) mod 128 =? (if imm then 19 else 51)).
Definition match_r imm c r := NoWrite.lit (RdPlan.key r) =? pattern imm c mod 2^32.
Fixpoint find imm c xs :=
  match xs with
  | [] => False
  | r::tl => if outside imm r then find imm c tl else
    NoWrite.kind (RdPlan.key r) = NoWrite.Rtype /\
    (if match_r imm c r then RdPlan.extra r = [] /\ RdPlan.payload r = selected imm c else find imm c tl)
  end.
Lemma found imm c : find imm c RdPlan.rows.
Proof. destruct imm,c;vm_compute;repeat constructor. Qed.
Lemma lookup_rows st x imm c xs : encoding x imm c -> find imm c xs ->
  RdLookup.lookup st x xs = Some (selected imm c).
Proof.
  intros [O [F H]].
  assert (R:bitSlice x 0 7 = (if imm then 19 else 51)).
  { rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.div_1_r. exact O. }
  assert (D:RdDecode.pattern x NoWrite.Rtype = pattern imm c).
  { cbn [RdDecode.pattern]. rewrite F,R,H. reflexivity. }
  induction xs as [|r tl IH];[contradiction|]. cbn [find RdLookup.lookup].
  destruct (outside imm r) eqn:P.
  - intro T. destruct (RdDecode.matches_word x (RdPlan.key r)) eqn:M;[|exact (IH T)].
    unfold outside in P. rewrite (Upper.opcode _ _ M),O,Z.eqb_refl in P. discriminate.
  - intros [K T]. unfold RdDecode.matches_word. rewrite K,D. unfold match_r in T.
    destruct (NoWrite.lit _ =? _);[destruct T as [-> ->];reflexivity|exact (IH T)].
Qed.
Lemma write d st x imm c pc : observed d st -> encoding x imm c ->
 UValue.write st x pc=Some (result c (word st 215200) (pick st 5 (rate imm))).
Proof.
 intros H K. unfold UValue.write,RdLookup.source.
 rewrite (proj1 K),(lookup_rows st x imm c _ K (found imm c)).
 pose proof (ShiftRef.read _ _ H imm c) as T. destruct imm; exact (f_equal (@Some Z) T).
Qed.
Definition comparator c := match c with
 | SLL=>NoWrite.Entry 209680 145 4115 NoWrite.Rtype
 | SRL=>NoWrite.Entry 209679 144 20499 NoWrite.Rtype
 | SRA=>NoWrite.Entry 209667 143 1073762323 NoWrite.Rtype end.
Lemma hit d st c : observed d st -> encoding (word st 209152) true c ->
 flag st (NoWrite.pin (comparator c))=true.
Proof.
 intros H (O & F & U).
 assert (V:NoWrite.valid (comparator c)) by (destruct c;vm_compute;repeat constructor;discriminate).
 rewrite (RdDecode.compare _ _ H _ V). unfold RdDecode.matches_word.
 assert (R:bitSlice (word st 209152) 0 7=19).
 { rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.div_1_r. exact O. }
 destruct c;cbn [comparator NoWrite.kind RdDecode.pattern];rewrite F,U,R;reflexivity.
Qed.
End ShiftLookup.
