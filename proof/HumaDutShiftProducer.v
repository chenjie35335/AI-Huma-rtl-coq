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
From Huma Require Import HumaDutReadZero HumaDutLogicExecution HumaDutArb HumaDutExMulWinner HumaDutArbSources.
From Huma Require Import HumaDutStatusBits HumaDutShiftExecution HumaDutShiftRef HumaDutShiftLookup HumaDutNpcNextField.
Module ShiftProducer.
Import ShiftRef Sequential.
Definition count st x (imm:bool) := if imm then bitSlice x 20 25 else bitSlice (word st 215215) 0 5.
Definition data s k i x imm c:=let st:=fst (s (S k)) in
 ShiftExecution.data s k i c (word st 215200) (count st x imm).
Lemma low x:bitSlice (NpcNextIndirect.immediate x) 0 5=bitSlice x 20 25.
Proof.
 unfold NpcNextIndirect.immediate. cbv zeta.
 rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.div_1_r.
 replace (5-0) with 5 by lia.
 rewrite MemAlign.lower by lia. unfold NpcNextField.field,StatusBits.field.
 rewrite !bitSlice_alt by lia. unfold bitSlice'.
 rewrite Z.mod_mod_divide by (exists 128;reflexivity). reflexivity.
Qed.
Theorem value start env s k imm c :
 DutTrace.legal start env s (S k) ->
 let prev:=fst (s k) in let st:=fst (s (S k)) in let i:=Slots.slot (env (S k)) in
 let x:=fetch env s k i in
 Priority.event (env k) (env (S k)) prev i ->
 Arithmetic.normal env s k i -> encoding x imm c -> data s k i x imm c ->
 Arithmetic.value_ok env s k i.
Proof.
 intros L prev st i x E N Enc W _.
 pose proof (Arithmetic.active _ _ _ _ L E) as A.
 destruct (Arithmetic.facts _ _ _ _ L E N) as (_ & Acc & _).
 pose proof (LoadFetch.fetch _ _ _ _ L A) as F. rewrite Acc in F.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 rewrite (FetchLine.previous _ _ _ _ _ L I),(instruction _ _ _ _ _ P I) in F.
 fold st i x in F. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 assert (Y:pick st 5 (rate imm)=count st x imm).
 { destruct imm;[|reflexivity].
   change (bitSlice (word st 21386) 0 5=bitSlice x 20 25).
   assert (K:encoding (word st 209152) true c) by (rewrite F;exact Enc).
   rewrite (AddImmediate.all_immediates d st H A Acc (or_intror (ex_intro _ c K))),F,low. reflexivity. }
 fold st i prev x. rewrite (ShiftLookup.write d st x imm c _ H Enc),Y.
 rewrite <- (ExLoadReplay.on_trace _ _ _ _ i P).
 f_equal. symmetry. exact (ShiftExecution.result_at _ _ _ _ _ _ _ _ L E
   (proj1 (proj1 (orb_false_iff _ _) (proj1 N))) W).
Qed.
End ShiftProducer.
