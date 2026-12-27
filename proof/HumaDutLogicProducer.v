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
Module LogicProducer.
Import ReadZero Sequential ExAlu Arb ArbSources.
Definition encoding x c := x mod 128=19 /\ bitSlice x 12 15=code c /\ arithmetic c=false.
Definition target c:=parts (parts 0 (code c) 17 3) (parts 0 19 5 7) 20 12.
Definition port c:=match c with
 | AND => L 27331 826 306 | OR => L 25995 826 305 | _ => L 24425 826 304 end.
Definition pin c := Result.Normal (Tap (id (port c)) 32 None (page (port c)) (idx (port c))).
Lemma reference d st c : observed d st -> arithmetic c=false ->
 word st (id (port c))=result c (word st 215200) (word st 21386).
Proof.
 intros H K.
 assert (W:binary c (port c) ExAlu.left (L 21386 465 217) /\ atwidth (port c) 32).
 { destruct c;try discriminate;vm_compute;repeat constructor. }
 exact (ExMulWinner.read_word _ _ H _ _ _ (proj2 W) (evaluate _ _ H c _ _ _ _ _ (proj1 W)
    (PhysicalPc.get _ _ H 215200 32 826 228 ltac:(vm_compute;auto))
    (PhysicalPc.get _ _ H 21386 32 465 217 ltac:(vm_compute;auto)))).
Qed.
Fixpoint find c xs :=
 match xs with
 | []=>False
 | r::tl=> if NoWrite.lit (RdPlan.key r) mod 128 =? 19 then
     if NoWrite.lit (RdPlan.key r) =? target c then
       NoWrite.kind (RdPlan.key r)=NoWrite.Code /\ RdPlan.extra r=[] /\ RdPlan.payload r=pin c
     else NoWrite.lit (RdPlan.key r) mod 2^25<>target c /\ (NoWrite.kind (RdPlan.key r)=NoWrite.Code \/ NoWrite.kind (RdPlan.key r)=NoWrite.Rtype) /\ find c tl
   else find c tl
 end.
Lemma found c : arithmetic c=false -> find c RdPlan.rows.
Proof. destruct c;try discriminate;intro;vm_compute;repeat split;first [discriminate|left;reflexivity|right;reflexivity]. Qed.
Lemma show_target (k:ExAlu.kind) : target k mod 2^32 = target k.
Proof. destruct k;reflexivity. Qed.
Lemma lookup c st x xs : encoding x c -> find c xs -> RdLookup.lookup st x xs=Some (pin c).
Proof.
 intros [O [F KK]].
 assert (R:bitSlice x 0 7 =19).
 { rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.div_1_r. exact O. }
 assert (D:RdDecode.pattern x NoWrite.Code=target c).
 { cbn [RdDecode.pattern]. rewrite F,R. reflexivity. }
 induction xs as [|r tl IH];[contradiction|]. cbn [find RdLookup.lookup].
 destruct (NoWrite.lit (RdPlan.key r) mod 128 =? 19) eqn:P.
 - destruct (NoWrite.lit (RdPlan.key r) =? target c) eqn:B.
   2: { intros [Miss [[J|J] Rest]]; unfold RdDecode.matches_word;rewrite J.
     - rewrite D. rewrite (show_target c). rewrite B. exact (IH Rest).
     - destruct (NoWrite.lit (RdPlan.key r) =? RdDecode.pattern x NoWrite.Rtype mod 2^32) eqn:Y;[|exact (IH Rest)]. exfalso. apply Miss. apply Z.eqb_eq in Y. rewrite Y,Z.mod_mod_divide by (exists 128;reflexivity). cbn [RdDecode.pattern]. rewrite F,R,MemAlign.lower by lia. destruct c;reflexivity. }
   intros [K [T Q]]. unfold RdDecode.matches_word. rewrite K,D,T,Q.
   rewrite (show_target c). now rewrite B.
 - intro T. destruct (RdDecode.matches_word x (RdPlan.key r)) eqn:M;[|exact (IH T)].
   rewrite (Upper.opcode _ _ M),O in P. discriminate.
Qed.
Definition data s k i x c := LogicExecution.data s k i c
 (word (fst (s (S k))) 215200) (NpcNextIndirect.immediate x).
Theorem value start env s k c :
 DutTrace.legal start env s (S k) ->
 let prev:=fst (s k) in let st:=fst (s (S k)) in let i:=Slots.slot (env (S k)) in
 let x:=fetch env s k i in
 Priority.event (env k) (env (S k)) prev i ->
 Arithmetic.normal env s k i -> encoding x c -> data s k i x c ->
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
 pose proof (AddImmediate.extended d st H A Acc) as Y. rewrite F in Y.
 destruct Enc as [O [B C]].
 assert (K:AddImmediate.supported (LoadHistory.key x)).
 { unfold LoadHistory.key,LoadHistory.funct3. rewrite B.
   rewrite <- SeqFetch.key_low,NormalBank.low,O.
   unfold AddImmediate.supported. destruct c;try discriminate;cbn;auto 8. }
 specialize (Y K).
 assert (G:ArbReplay.read s k i=result c (word st 215200) (NpcNextIndirect.immediate x)).
 { exact (LogicExecution.result_at _ _ _ _ _ _ _ _ L E
   (proj1 (proj1 (orb_false_iff _ _) (proj1 N))) W). }
 fold st i prev x. unfold UValue.write,RdLookup.source.
 rewrite O,(lookup c st x _ (conj O (conj B C)) (found c C)),<- (ExLoadReplay.on_trace _ _ _ _ i P),G.
 change (Some (word st (id (port c)))=Some (result c (word st 215200) (NpcNextIndirect.immediate x))).
 rewrite (reference d st c H C),Y. reflexivity.
Qed.
End LogicProducer.

