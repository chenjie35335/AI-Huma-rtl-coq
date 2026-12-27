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
From Huma Require Import HumaDutAddProducer HumaDutPrf HumaDutWbRobCommit HumaDutArbResults
 HumaDutRs1Rows HumaDutRs1Decode HumaDutReadTree HumaDutReadTree15 HumaDutReadRoute
 HumaDutRead HumaDutReadLanes HumaDutStqDataVersion HumaDutStqDataFold HumaDutReadZero
 HumaDutNpcNextField HumaDutStatusBits.
Module AddMove.
Import Sequential.
Definition version prev k i x :=
 let a:=bitSlice x 15 20 in
 if a =? 0 then (k,0) else StqDataVersion.version prev k i a.
Definition alias (s:nat->IFF) k i x :=
 let prev:=fst (s k) in let v:=version prev k i x in
 Prf.preg prev i=snd v /\
 (snd v<>0 -> fst v<>k ->
   ArbResults.results (fst (s (Nat.pred k))) (snd v)=[]).
Lemma bounded prev k i a : fst (StqDataVersion.version prev k i a)=Nat.pred k \/
 fst (StqDataVersion.version prev k i a)=k.
Proof.
 induction i as [|h IH];[left;reflexivity|]. cbn [StqDataVersion.version].
 destruct (StqDataFold.hit prev h a);[right;reflexivity|exact IH].
Qed.
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (k:nat).
Let prev:=fst (s k).
Let st:=fst (s (S k)).
Let i:=Slots.slot (env (S k)).
Let x:=fetch env s k i.
Hypothesis L:DutTrace.legal start env s (S k).
Hypothesis E:Priority.event (env k) (env (S k)) prev i.
Hypothesis C:Arithmetic.normal env s k i.
Lemma replay : alias s k i x ->
 ArbReplay.read s k i=StqDataVersion.fetch s (version prev k i x).
Proof.
 intros [T W]. unfold StqDataVersion.fetch. fold prev in T,W.
 change ((if Prf.preg prev i =? 0 then 0 else ArbReplay.replay s (Prf.preg prev i) k)=StqDataVersion.fetch s (version prev k i x)). unfold StqDataVersion.fetch.
 rewrite T. destruct (snd (version prev k i x) =? 0) eqn:Z;[reflexivity|].
 apply Z.eqb_neq in Z. specialize (W Z).
 destruct (Nat.eq_dec (fst (version prev k i x)) k) as [F|F];[now rewrite F|].
 specialize (W F).
 assert (Y:fst (version prev k i x)=Nat.pred k).
 { unfold version in F |- *. destruct (_ =? _);[contradiction|].
   destruct (bounded prev k i (bitSlice x 15 20));congruence. }
 rewrite Y. pose proof (WbRobCommit.running _ _ _ _ (DutEdge.previous _ _ _ _ L) (proj1 (proj2 E))) as R.
 destruct k;[reflexivity|]. cbn [ArbReplay.replay Nat.pred] in W |- *.
 unfold ArbReplay.advance. rewrite R,W. reflexivity.
Qed.
Lemma operand : AddProducer.encoding x ->
 word st 215200=StqDataVersion.fetch s (version prev k i x).
Proof.
 intros [O B].
 pose proof (Arithmetic.active _ _ _ _ L E) as A.
 destruct (Arithmetic.facts _ _ _ _ L E C) as (_ & Acc & M & _).
 pose proof (LoadFetch.fetch _ _ _ _ L A) as F. rewrite Acc in F.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 rewrite (FetchLine.previous _ _ _ _ _ L I),(instruction _ _ _ _ _ P I) in F.
 fold st i x in F. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 assert (Use:ReadTree.any st (ReadTree.tests Decode15.enables)=true).
 { apply existsb_exists. exists 209729. split;[vm_compute;auto 40|].
   pose proof (decode_eq _ _ H 209729 198 151 19 ltac:(vm_compute;reflexivity) ltac:(lia)) as D.
   fold st in D. rewrite (ReadRoute.bit_value _ _ _ _ D).
   unfold LoadLogic.hit,LoadLogic.decode. rewrite F,B.
   assert (R:bitSlice x 0 7=19).
   { rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.div_1_r. exact O. }
   rewrite R. reflexivity. }
 destruct (Rs1Decode.selects _ _ H A Acc Use) as [U R]. fold st in R. rewrite F in R.
 destruct (DutRead.read_pair _ _ _ _ L) as (Addr & Addr2 & Data & Data2).
 pose proof (Capture.previous _ _ _ _ _ _ i L instruction_ff) as J.
 specialize (M (or_intror Acc)). pose proof (eq_trans J (eq_trans M (instruction _ _ _ _ _ P I))) as J1. clear J. rename J1 into J.
 fold st i in Addr,Addr2,Data,Data2. fold st i x in J. rewrite J in Addr,Addr2,Data,Data2.
 rewrite (Rs1Rows.read d st _ _ _ _ H Addr Addr2 R U Data Data2).
 - unfold version. cbv zeta. destruct (bitSlice x 15 20 =? 0) eqn:Z.
   + apply Z.eqb_eq in Z. rewrite Z. exact (ReadZero.zero_after _ _ _ _ L i I).
   + apply Z.eqb_neq in Z. apply (StqDataVersion.at_slot _ _ _ _ _ _ L (proj1 (proj2 E)) I).
     pose proof (proj1 Addr). lia.
 - intro Q. rewrite Q. exact (ReadZero.zero_after _ _ _ _ L i I).
 - intro Q. now rewrite Q.
Qed.
Theorem value : AddProducer.encoding x ->
 bitSlice x 20 32=0 -> alias s k i x -> Arithmetic.value_ok env s k i.
Proof.
 intros Enc Z W. apply (AddProducer.computed _ _ _ _ L E C Enc).
 change (ArbReplay.read s k i=(word st 215200+NpcNextIndirect.immediate x) mod 2^32).
 assert (I:NpcNextIndirect.immediate x=0).
 { unfold NpcNextIndirect.immediate,NpcNextField.field,StatusBits.field.
   change (20+12) with 32. rewrite Z. reflexivity. }
 rewrite I,Z.add_0_r,(replay W),<- (operand Enc).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 symmetry. apply Z.mod_small.
 exact (proj1 (good_tap d st H 32 (Tap 215200 32 None 826 228)
   ltac:(lia) ltac:(vm_compute;auto))).
Qed.
End Trace.
End AddMove.
