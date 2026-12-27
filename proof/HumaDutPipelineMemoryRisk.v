From Huma Require Import HumaDutPipelineIntegerWbBits HumaDutPipelineStoreCross.
From Huma Require Import HumaDutPipelineIntegerWbCross.
From Huma Require Import HumaDutPipelinePulseOrigin.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots.
Import Frame Bus.
From Huma Require Import HumaDutPriority HumaDutEdge HumaDutEdgeRetire.

From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutLoadDecode.
From Huma Require Import HumaDutFaultData HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutIrqWinner HumaDutOrdinaryEntry HumaDutPipelineWidth HumaDutGprOrigin
 HumaDutGprOriginMatch HumaDutStqFastTypeQNoA.
From Huma Require Import HumaDutPipelineStore.
From Huma Require Import HumaDutPipelineFetchReport HumaDutPipelineStorePorts
 HumaDutPipelineStoreMasks HumaDutStqWrite HumaDutPipelineAddress HumaDutPipelineStore
 HumaDutStqFastTypeQBSingleChecker.

From Huma Require Import HumaDutStqTrace HumaDutStqHistory HumaDutStqStaHistory HumaDutStqStaResult
 HumaDutStqStaWitness HumaDutStqFastTypeQBFPacket HumaDutFrontRetired HumaDutMatchReplay
 HumaDutLoadAddress HumaDutStqFastPayload HumaDutStoreDecode HumaDutStqFastOutputs HumaDutEdgeRetire
 HumaDutStoreLanes HumaStore.
From Huma Require Import HumaDutStqFastTypeQBHeldChecker HumaDutStoreDecodeData HumaDutMemStep HumaDutStqWrite.
From Huma Require Import HumaDutPipelineStoreStrobe HumaDutPipelineStoreReport
 HumaDutPipelineStoreExact HumaDutPipelineStoreChecker HumaDutPipelineOrdinaryExact
 HumaDutPipelineSv32Store HumaDutPipelineClosure HumaDutChecker.
From Huma Require Import HumaDutPipelineStoreLanes HumaDutPipelinePulseStore
 HumaDutPipelinePulseEvidence HumaDutPipelineStoreControl HumaDutPipelineRegular
 HumaDutPipelineIrqAdmits HumaDutPipelineTrapEvent HumaDutIrqExact HumaDutCsrIrq HumaDutLdEnable.
From Huma Require Import HumaDutPipelineStoreBundle HumaDutPipelineStoreSplit.
From Huma Require Import HumaDutPipelineStorePhysical HumaDutPipelineDataEffective
 HumaDutStqStaReference HumaDutStqDataVersion HumaDutPipelineWidth HumaDutPipelineStoreMasks
 HumaDutPipelineFetchReport HumaDutPipelineSv32Store HumaDutReadRoute HumaDutLoadDecode
 HumaDutCapture HumaDutCapture0 HumaDutReadTrace HumaDutRs2 HumaDutNoWrite HumaDutSequential HumaDutFetchLine HumaDutLoadFetch.
From Huma Require Import HumaDutStqFastTypeQBPayload HumaDutStqFastTypeQBPayloadAge
 HumaDutStqFastTypeQBPayloadRoutes HumaDutStqFastTypeQBHeldReplay HumaDutStqFastTypeQBStdNormal
 HumaDutStqFastTypeQBWakeName HumaDutStqFastTypeQBFProducer HumaDutStqDataHistory HumaDutStqDataResolve
 HumaDutStqDataProducer HumaDutStqDataIssue HumaDutStqDataPrf HumaDutStqDataSelect HumaDutStqHistory
 HumaDutStqTrace HumaDutStqWrite HumaDutPipelineStorePorts HumaDutPipelinePulseEvidence
 HumaDutNpcDeepLdIqNetworks HumaDutStqDataTag HumaDutFrontRetired HumaDutPipelineStoreBefore.
From Huma Require Import HumaDutSharedIssue HumaDutGprOriginCommit.
From Huma Require Import HumaDutNpcDeepStaTlbRsIssue HumaDutNpcDeepStaTlbBase
 HumaDutNpcDeepStaTlbClosed HumaDutPipelinePulseStore HumaDutAddMove HumaDutPipelineOperandGrant.
From Huma Require Import HumaDutPipelineStoreBase HumaDutPipelineLoadBase HumaDutPipelineStoreLocal
 HumaDutPipelineStoreSample HumaDutPipelineWakeFind HumaDutPipelineIntegerReplay HumaDutPipelineIntegerCross
 HumaDutPipelineRegisterReference HumaDutStqFastTypeQBPaidResident HumaDutWbRobNonzero HumaDutRobDonePhysical
 HumaDutStqFastTypeQBWakeLaunch HumaDutNpcDeepStaTlbDispatchVA HumaDutStqFastTypeQBWidthHistory
 HumaDutLdOwnerRead HumaStore.
From Huma Require Import HumaDutPipelineImmSaturated HumaDutPipelineLoadExtra HumaDutPipelineStoreExtra
 HumaDutPipelineIntegerReplay HumaDutPipelineDualDecide HumaDutPipelineEpochScan HumaDutPipelinePulseCheck
 HumaDutArbResults HumaDutStqDataVersion HumaDutPipelineStoreBefore HumaDutAddMove HumaDutStqFastTypeStore
 HumaDutGprPositiveLookup HumaDutPipelineBranch HumaDutNpcDeepVector HumaDutPipelineRegisterReference.
Module PipelineMemoryRisk.
Import PipelineIntegerReplay PipelineIntegerWbBits StqDataVersion.

(* Of all writes to the physical source, only the most recent two can
   straddle the sampling of the consumer. *)
Fixpoint latest (s:nat->IFF) v (h:nat):option nat:=
 match h with
 | O=>None
 | S t=>match ArbResults.results (fst(s t)) v with []=>latest s v t | _=>Some t end
 end.
Definition either s (v:nat*Z) (f:nat->bool):=
 match latest s (snd v) (fst v) with
 | None=>false
 | Some t=> f t || match latest s (snd v) t with None=>false | Some p=>f p end
 end.
Lemma last (s:nat->IFF) v h p:(p<h)%nat -> ArbResults.results (fst(s p)) v<>[] ->
 (forall t,(p<t<h)%nat -> ArbResults.results (fst(s t)) v=[]) ->
 latest s v h=Some p.
Proof.
 induction h as [|h IH];[lia|]. intros J W G. cbn [latest].
 destruct (Nat.eq_dec p h) as [->|Ne].
 - destruct (ArbResults.results (fst(s h)) v);[contradiction|reflexivity].
 - rewrite G by lia. apply IH;[lia|exact W|intros;apply G;lia].
Qed.
Definition collision s p:=
 existsb (fun q=>PipelineEpochScan.bad s (p-2)%nat (Z.of_nat q)) (seq 0 64).
Lemma trace (s:nat->IFF) p k n (v:nat*Z) (f:nat->bool):
 (17<=p<k)%nat -> PipelineIntegerWbCross.changed s p k (fst v) n (snd v) ->
 f p=true -> either s v (fun t=>collision s t && f t)=true.
Proof.
 intros J C F.
 destruct C as [(u&q&U&_&_&_&_&_&_&_&_&_&Mid&Rest&_&_&Diff) [(r&R&S0&_&B&D) (t0&q0&_&_&(_&_&_&tail&_&Or&_)&_&_&Ne)]].
 assert (Hit:collision s p=true).
 { apply existsb_exists. exists (Z.to_nat r). split;[apply in_seq;lia|].
   unfold PipelineEpochScan.bad;cbv zeta. replace (S(S(p-2))) with p by lia.
   rewrite Z2Nat.id by lia. rewrite !andb_true_iff,Z.eqb_eq,PipelinePulseCheck.conflict_spec. auto. }
 assert (W:ArbResults.results (fst(s p)) (snd v)<>[]).
 { intro M. assert (Zero:merged s p (snd v)=0) by (unfold merged;now rewrite M).
   rewrite Zero in Or,Ne. symmetry in Or. apply Z.lor_eq_0_iff in Or. exact (Ne (eq_sym (proj1 Or))). }
 unfold either. destruct (ArbResults.results (fst(s u)) (snd v)) eqn:E.
 - assert (End:latest s (snd v) (fst v)=Some p).
   { apply last;[lia|exact W|]. intros t T. destruct (Nat.lt_trichotomy t u) as [G|[->|G]];[apply Mid;lia|exact E|apply Rest;lia]. }
   now rewrite End,Hit,F.
 - rewrite (last s (snd v) (fst v) u (proj2 U) ltac:(rewrite E;discriminate) Rest),
    (last s (snd v) u p ltac:(lia) W Mid),Hit,F,orb_true_r. reflexivity.
Qed.
Definition differs s (v:nat*Z) (p:nat):=negb (merged s p (snd v)=?fetch s v).
Definition recent s (v:nat*Z):=negb (snd v=?0) &&
 either s v (fun p=>collision s p && differs s v p).
Lemma necessary s p k n (v:nat*Z):
 (17<=p<k)%nat -> snd v<>0 -> PipelineIntegerWbCross.changed s p k (fst v) n (snd v) ->
 recent s v=true.
Proof.
 intros J V C. unfold recent. rewrite (proj2 (Z.eqb_neq _ _) V),andb_true_l.
 apply (trace _ _ k n _ (differs s v) J C).
 destruct C as (_&_&t&q&_&_&_&_&R&D). unfold differs,fetch. rewrite (proj2 (Z.eqb_neq _ _) V),R.
 now rewrite (proj2 (Z.eqb_neq _ _) D).
Qed.
Definition blocked s (v:nat*Z) w:=
 ((snd v=?0) || (fetch s v mod 2^w=?2^w-1)) ||
 negb (either s v (fun p=>collision s p && negb (merged s p (snd v) mod 2^w=?fetch s v mod 2^w))).
Lemma covered s p k n (v:nat*Z) w:
 0<=w -> blocked s v w=true -> (17<=p<k)%nat -> snd v<>0 ->
 PipelineIntegerWbCross.changed s p k (fst v) n (snd v) -> ~extra s p v w.
Proof.
 intros W H J V C E.
 apply (proj2 (extra_iff _ _ _ _ _ _ V W C)) in E.
 unfold blocked in H. rewrite (proj2 (Z.eqb_neq _ _) V),orb_false_l,orb_true_iff,Z.eqb_eq in H.
 destruct H as [H|H].
 - apply (proj1 (strict _ _ _ _ _ _ V W C)) in E.
   pose proof (Z.mod_pos_bound (merged s p (snd v)) (2^w) (Z.pow_pos_nonneg 2 w ltac:(lia) W)). lia.
 - rewrite negb_true_iff in H.
   rewrite (trace _ _ _ _ _ (fun p=>negb (merged s p (snd v) mod 2^w=?fetch s v mod 2^w)) J C
     (proj2 (negb_true_iff _) (proj2 (Z.eqb_neq _ _) E))) in H. discriminate.
Qed.
Definition consumers:=PipelineImmRisk.consumers.
Section Step.
Variables (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let v b:=PipelineRegisterReference.version old j i x b.
Definition base:=blocked s (v false) (address old i).
Definition payload:=blocked s (v true) (PipelineStoreBefore.width env s j).
Definition reads x b:=
 let op:=x mod 128 in
 (op=?51) || (op=?99) || (negb b && ((op=?19) || (op=?103))).
Definition closed:=
 let op:=x mod 128 in
 if op=?35 then base && payload else
 if op=?3 then base else
 negb ((reads x false && recent s (v false)) || (reads x true && recent s (v true))).
Lemma time p z k:(17<=PipelineWakeFind.stamp p z)%nat -> (p<k)%nat ->
 (17<=PipelineWakeFind.stamp p z<k)%nat.
Proof. unfold PipelineWakeFind.stamp. destruct (z<?4)%nat;lia. Qed.
Lemma address_safe:base=true -> PipelineStoreExtra.address_ok env s j.
Proof.
 intros H a b _ R k l _ _ p d z [P _] _ [J _] C.
 exact (covered s _ _ _ (v false) _ (addr_width _ _) H (time _ _ _ J P) (fun X=>Z.lt_neq _ _ (proj1 R) (eq_sym X)) C).
Qed.
Lemma data_safe:payload=true -> PipelineStoreExtra.data_ok env s j.
Proof.
 intros H a b _ R k l _ _ p d z [P _] _ [J _] C.
 exact (covered s _ _ _ (v true) _ (data_width _ _ _) H (time _ _ _ J P) R C).
Qed.
Lemma load_safe:base=true -> ~PipelineLoadExtra.harmful env s j.
Proof.
 intros H (k&b&h&a&m&l&_&R&_&p&d&z&[P _]&_&[J _]&C&E).
 exact (covered s _ _ _ (v false) _ (addr_width _ _) H (time _ _ _ J P) R C E).
Qed.
Lemma release b p k n:closed=true ->
 (x mod 128=51 \/ x mod 128=99 \/ (x mod 128=19 \/ x mod 128=103) /\ b=false) ->
 (17<=p<k)%nat -> 0<snd (v b)<128 ->
 PipelineIntegerWbCross.changed s p k (fst (v b)) n (snd (v b)) -> False.
Proof.
 intros H O J V C.
 assert (A:reads x b=true).
 { unfold reads;cbv zeta. rewrite !orb_true_iff,andb_true_iff,negb_true_iff,!orb_true_iff,!Z.eqb_eq. tauto. }
 pose proof (necessary s p k n (v b) J ltac:(lia) C) as B.
 unfold closed in H;cbv zeta in H. destruct (Z.eqb_spec (x mod 128) 35);[lia|].
 destruct (Z.eqb_spec (x mod 128) 3);[lia|].
 rewrite negb_true_iff,orb_false_iff in H. destruct b;[destruct H as [_ H]|destruct H as [H _]];
 rewrite A,B in H;discriminate H.
Qed.
Theorem clear:closed=true -> consumers env s j.
Proof.
 intro H. unfold consumers,PipelineImmRisk.consumers;cbv zeta;fold i x.
 split.
 - intros _ _ (t&m&p&u&q&_&_&_&_&_&_&_&_&b&h&d&z&O&V&[P _]&_&J&_&C).
   exfalso. exact (release b _ q d H ltac:(tauto) (time _ _ _ J P) V C).
 - split.
   + intros _ _ (t&m&u&q&b&p&n&z&_&_&_&O&V&[P _]&_&J&_&_&C&_).
     exact (release b _ q n H ltac:(tauto) (time _ _ _ J P) V C).
   + split;intro K;unfold closed in H;cbv zeta in H.
     * rewrite (StqFastTypeStore.store_opcode _ K) in H.
       change (base && payload=true) in H. apply andb_true_iff in H as [U W].
       exact (conj (address_safe U) (data_safe W)).
     * rewrite (StqFastTypeStore.load_opcode _ K) in H. exact (load_safe H).
Qed.
Theorem exact:consumers env s j <-> (closed=false -> consumers env s j).
Proof. split;[auto|]. intro H. destruct closed eqn:C;[exact (clear C)|exact (H eq_refl)]. Qed.
End Step.
End PipelineMemoryRisk.
