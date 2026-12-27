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
Module AddProducer.
Import Sequential.
Definition encoding x := x mod 128=19 /\ bitSlice x 12 15=0.
Definition pin := Result.Normal (Tap 212477 32 None 826 343).
Fixpoint find xs :=
 match xs with
 | []=>False
 | r::tl=> if NoWrite.lit (RdPlan.key r) mod 128 =? 19 then
     if NoWrite.lit (RdPlan.key r) =? 19 then
       NoWrite.kind (RdPlan.key r)=NoWrite.Code /\ RdPlan.extra r=[] /\ RdPlan.payload r=pin
     else NoWrite.lit (RdPlan.key r) mod 2^25<>19 /\ (NoWrite.kind (RdPlan.key r)=NoWrite.Code \/ NoWrite.kind (RdPlan.key r)=NoWrite.Rtype) /\ find tl
   else find tl
 end.
Lemma found : find RdPlan.rows.
Proof. vm_compute;repeat split;first [discriminate|left;reflexivity|right;reflexivity]. Qed.
Lemma lookup st x xs : encoding x -> find xs -> RdLookup.lookup st x xs=Some pin.
Proof.
 intros [O F].
 assert (R:bitSlice x 0 7 =19).
 { rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.div_1_r. exact O. }
 assert (D:RdDecode.pattern x NoWrite.Code=19).
 { cbn [RdDecode.pattern]. rewrite F,R. reflexivity. }
 induction xs as [|r tl IH];[contradiction|]. cbn [find RdLookup.lookup].
 destruct (NoWrite.lit (RdPlan.key r) mod 128 =? 19) eqn:P.
 - destruct (NoWrite.lit (RdPlan.key r) =? 19) eqn:B.
   2: { intros [Miss [[J|J] Rest]]; unfold RdDecode.matches_word;rewrite J.
     - rewrite D. change (19 mod 2^32) with 19. rewrite B. exact (IH Rest).
     - destruct (NoWrite.lit (RdPlan.key r) =? RdDecode.pattern x NoWrite.Rtype mod 2^32) eqn:Y;[|exact (IH Rest)]. exfalso. apply Miss. apply Z.eqb_eq in Y. rewrite Y,Z.mod_mod_divide by (exists 128;reflexivity). cbn [RdDecode.pattern]. rewrite F,R,MemAlign.lower by lia. reflexivity. }
   intros [K [T Q]]. unfold RdDecode.matches_word. rewrite K,D,T,Q.
   change (19 mod 2^32) with 19. now rewrite B.
 - intro T. destruct (RdDecode.matches_word x (RdPlan.key r)) eqn:M;[|exact (IH T)].
   rewrite (Upper.opcode _ _ M),O in P. discriminate.
Qed.
Definition data s k i x := UpperExecution.data s k i false
 (word (fst (s (S k))) 215200) (NpcNextIndirect.immediate x).
Theorem computed start env s k :
 DutTrace.legal start env s (S k) ->
 let prev:=fst (s k) in let st:=fst (s (S k)) in let i:=Slots.slot (env (S k)) in
 let x:=fetch env s k i in
 Priority.event (env k) (env (S k)) prev i ->
 Arithmetic.normal env s k i -> encoding x ->
 ArbReplay.read s k i=(word st 215200+NpcNextIndirect.immediate x) mod 2^32 ->
 Arithmetic.value_ok env s k i.
Proof.
 intros L prev st i x E N Enc G _.
 pose proof (Arithmetic.active _ _ _ _ L E) as A.
 destruct (Arithmetic.facts _ _ _ _ L E N) as (_ & Acc & _).
 pose proof (LoadFetch.fetch _ _ _ _ L A) as F. rewrite Acc in F.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 rewrite (FetchLine.previous _ _ _ _ _ L I),(instruction _ _ _ _ _ P I) in F.
 fold st i x in F. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (AddImmediate.immediate_value d st H A Acc) as Y. rewrite F in Y.
 destruct Enc as [O B].
 assert (K:LoadHistory.key x=19).
 { unfold LoadHistory.key,LoadHistory.funct3. rewrite B.
   rewrite <- SeqFetch.key_low,NormalBank.low,O. reflexivity. }
 specialize (Y K).
 fold st i prev x. unfold UValue.write,RdLookup.source.
 rewrite O,(lookup st x _ (conj O B) found),<- (ExLoadReplay.on_trace _ _ _ _ i P),G.
 change (Some (word st 212477)=Some ((word st 215200+NpcNextIndirect.immediate x) mod 2^32)).
 rewrite (NpcNextStep.add_reg d st H),Y. reflexivity.
Qed.
Theorem value start env s k :
 DutTrace.legal start env s (S k) ->
 let prev:=fst (s k) in let st:=fst (s (S k)) in let i:=Slots.slot (env (S k)) in
 let x:=fetch env s k i in
 Priority.event (env k) (env (S k)) prev i ->
 Arithmetic.normal env s k i -> encoding x -> data s k i x ->
 Arithmetic.value_ok env s k i.
Proof.
 intros L prev st i x E N Enc W. apply (computed _ _ _ _ L E N Enc).
 exact (UpperExecution.result_at _ _ _ _ _ _ _ _ L E
   (proj1 (proj1 (orb_false_iff _ _) (proj1 N))) W).
Qed.
End AddProducer.


