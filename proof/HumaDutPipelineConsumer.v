From Coq Require Import List ZArith Bool Lia PrimString Permutation.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs declsVModuleDecl.

From Huma Require Import HumaDutEnvironment HumaDutRefinement HumaDutValidation
 HumaDutCheckerOnly HumaDutChecker.
From Huma Require Import HumaDutPipelineDualChecker HumaDutPipelineBruBusyFault
 HumaDutPipelineBruBusyChecker HumaDutPipelineMemoryChecker HumaDutPipelinePulseEvidence
 HumaDutPipelinePulseFinal HumaDutPipelinePulseStore HumaDutPipelineIrqTarget
 HumaDutPipelineDirect HumaDutPipelineBranch HumaDutPipelineWalk HumaDutPipelineFetchReport
 HumaDutPipelineLoadChecker HumaDutPipelineLoadChosen HumaDutPipelineLoadReport HumaDutPipelineStoreReport
 HumaDutKnownMismatch HumaDutGprPositiveLookup HumaDutStqFastTypeQNoA HumaDutStqProtocol
 HumaDutLoadHistory HumaDutGprOrigin HumaDutGprOriginMatch HumaDutSlots HumaDutPriority
 HumaDutBus HumaDutIrqWinner HumaDutFaultData HumaDutFetchValid HumaDutCsrEvent
 HumaDutTrapNextAdmits HumaDutTrapNextVector HumaDutTrapNextEpc HumaDutSeip
 HumaDutSafety HumaDutEdge HumaDutFrame HumaDutWbRobRetained HumaDutResetFifthSafe.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutPipelineTrapTop HumaDutStqStaMode HumaDutReadTrace
 HumaDutEdgeRetire HumaDutRetirement HumaDutPipelineStoreChecker.
From Huma Require Import HumaDutCsrIrq.
From Huma Require Import HumaDutPipelineClosure HumaDutPipelineEpochScan HumaDutPipelineLoadHazard
 HumaDutPipelineStoreWindow HumaDutPipelineStoreResidency HumaDutPipelineLoadGuarded
 HumaDutCsrPathCommand HumaDutRobDoneSpan HumaDutPipelineLoadEqual HumaDutPipelineEpochService.
From Huma Require Import HumaDutLoadCore HumaDutStqFastTypeStore HumaDutNpcDeepVector.
Import LoadLogic.
From Huma Require Import HumaDutPipelineRetirement HumaDutPipelineDualWitness
 HumaDutPipelineWakeFind HumaDutPipelineRegisterReference HumaDutPipelinePulseCheck
 HumaDutStqFastTypeQBPayload HumaDutStqFastTypeQBPayloadAge HumaDutWbRobNonzero
 HumaDutGprIqLayout HumaDutGprIqGrant HumaDutNpcDeepIqHistory HumaDutNpcDeepRecord
 HumaDutRobDonePhysical HumaDutAddMove HumaDutStqDataVersion HumaDutLdOwnerRead
 HumaDutPipelineStoreFault HumaDutPipelineSv32Store HumaDutPipelinePulseRetire.
From Huma Require Import HumaDutNpcDeepLdAg HumaDutNpcDeepLdKeep.
From Huma Require Import HumaDutPipelineBruBusyWitness HumaDutPipelinePulseLoad.
Module PipelineConsumer.
Import Bus Frame PipelineClosure PipelineRetirement PipelineWakeFind.
Section Step.
Variables (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let base:=snd (AddMove.version old j i x).
Let data_tag:=snd (StqDataVersion.rs2 old j i x).
Import StqFastTypeQBPayload StqFastTypeQBPayloadAge.
Definition issued t m k b:=
 ((x mod 128=51 \/ x mod 128=19 /\ b=false) /\
  exists u,(u<6)%nat /\ GprIqGrant.route s t m k (GprIqLayout.arg u)) \/
 ((x mod 128=99 \/ x mod 128=103 /\ b=false) /\
  exists u,NpcDeepRecord.source s j old i (S k) u /\ NpcDeepIqHistory.path s t m k u).
Inductive source:nat->Z->nat->Prop:=
 | execute t m k b:WbRobNonzero.allocated_lane s j (RobPhysical.index old i) t m ->
   issued t m k b -> 0<snd (PipelineRegisterReference.version old j i x b)<128 ->
   source t (snd (PipelineRegisterReference.version old j i x b)) k
 | address a b k l:StqProtocol.stores (LoadHistory.key x)=true -> span env s j i a b ->
   0<base<128 -> last (sta env s j i) a j k l -> source (Nat.pred a) base k
 | payload a b k l:StqProtocol.stores (LoadHistory.key x)=true -> span env s j i a b ->
   data_tag<>0 -> last (std s j i) a j k l -> source (Nat.pred a) data_tag k
 | load_base k b h a m l:LoadHistory.loads (LoadHistory.key x)=true ->
   PipelinePulseFinal.route env s j k b h a m l -> base<>0 -> source h base (Nat.pred a).
Definition linked a q:=exists t v k p z,
 source t v k /\ (S k<j /\ p<k /\ z<18 /\ stamp p z=S(S a) /\ 17<=S(S a))%nat /\
 pulse s t v p (Z.to_nat (LdOwnerRead.index (fst(s(S(S a)))) q)) z.
Definition risk (P:nat->Z->Prop):=exists a q,(S(S a)+3<=j)%nat /\ 0<=q<64 /\
 linked a q /\ P a q.
Definition stale:=risk (fun a q=>PipelineLoadHazard.incident env s a q).
Definition wrap:=risk (fun a q=>PipelineEpochScan.bad s a q=true /\
 PipelineLoadHazard.wraps env s a q /\ PipelineEpochScan.scan s q a=true /\ PipelineEpochService.delay s a).
Lemma memory t v k:source t v k -> (S k<j)%nat ->
 PipelinePulseEvidence.hit env s t v k -> stale \/ wrap.
Proof.
 intros R T (p&z&a&q&[P [Z [E Y]]]&Q&V&W&D).
 assert (U:(S(S a)+3<=j)%nat) by (unfold stamp in E;destruct (z<?4)%nat;lia).
 assert (G:linked a q) by (exists t,v,k,p,z;split;[exact R|split;[lia|exact W]]).
 destruct D as [M|B];[left|right];exists a,q;auto.
Qed.
Lemma store: StqProtocol.stores (LoadHistory.key x)=true ->
 PipelinePulseEvidence.store_fault env s j -> stale \/ wrap.
Proof.
 intros A (a&b&R&[[V (k&l&T&H)]|[V (k&l&T&H)]]).
 - exact (memory _ _ _ (address a b k l A R V T) (proj2 (proj1 T)) H).
 - exact (memory _ _ _ (payload a b k l A R V T) (proj2 (proj1 T)) H).
Qed.
Lemma load:LoadHistory.loads (LoadHistory.key x)=true ->
 PipelinePulseFinal.witness env s j -> stale \/ wrap.
Proof.
 intros K (r&b&h&a&m&l&R&V&H). pose proof R as [[T _] [[_ [_ [B _]]] _]].
 exact (memory _ _ (Nat.pred a) (load_base r b h a m l K R V) ltac:(lia) H).
Qed.
Variable init:State.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Lemma execute_hit t v k p z n a q:
 source t v k -> (S k<j /\ p<k /\ z<18 /\ stamp p z=S(S a) /\ 17<=S(S a) /\ S(S a)+3<=j)%nat ->
 pulse s t v p n z -> 0<=q<64 ->
 NpcDeepLdAg.sent (fst(s(S(S a)))) q=true ->
 LdOwnerRead.index (fst(s(S(S a)))) q=Z.of_nat n ->
 NpcDeepLdKeep.state (fst(s(S(S a)))) q=9 ->
 PipelineLoadEqual.different (fst(s(S(S a)))) q ->
 PipelineLoadHazard.cause env s q a -> stale \/ wrap.
Proof.
 intros R T Y Q V X G D [U [M|W]].
 assert (A:linked a q).
 { exists t,v,k,p,z. split;[exact R|]. split;[lia|]. now rewrite X,Nat2Z.id. }
 - left. exists a,q. split;[lia|]. exact (conj Q (conj A (conj V (conj G (conj D (conj U M)))))).
 - right. exists a,q. split;[lia|]. split;[exact Q|]. split.
   + exists t,v,k,p,z. split;[exact R|]. split;[lia|]. now rewrite X,Nat2Z.id.
   + assert (B:PipelineLoadHazard.wraps env s a q) by exact (conj V (conj G (conj U W))).
     pose proof (WbRobRetained.prefix _ _ _ _ (S a) L ltac:(lia)) as J.
     pose proof (StqFastTypeQNoA.plain _ _ _ _ J ltac:(intros r b H;apply N;lia)) as Z.
     split.
     * unfold PipelineEpochScan.bad;cbv zeta.
       rewrite !andb_true_iff,Z.eqb_eq,PipelinePulseCheck.conflict_spec. auto.
     * exact (conj B (conj (PipelineEpochScan.found _ _ _ _ _ J Z Q B)
        (PipelineEpochService.necessary _ _ _ _ _ J Z Q B))).
Qed.
Lemma arithmetic:PipelineDualWitness.ambiguity env s j i -> stale \/ wrap.
Proof.
 intros (t&m&u&k&b&p&n&z&A&[U T]&G&O&B&[P Z]&Y&a&q&y&S0&J&_&_&Q&V&X&R&D&H).
 refine (execute_hit t _ k p z n a q (execute t m k b A _ B) _ Y Q V X R D H).
 - left. split;[exact O|exists u;auto].
 - lia.
Qed.
Lemma store_direct:word old 89879=0 -> IrqWinner.admits old -> PipelineDirect.direct old ->
 StqStaMode.direct old=true -> StqProtocol.stores (LoadHistory.key x)=true ->
 FaultData.aligned st -> ~KnownMismatch.seip env s j i ->
 (PhysicalChecker.checked st /\ PipelineStoreReport.lanes env s j) \/ stale \/ wrap.
Proof.
 intros F I D M K A G. pose proof (conj F (conj I D)) as B.
 assert (W:PipelineWalk.request env s j i x).
 { split;[intro H;rewrite (PipelineDirect.off s j B) in H;discriminate|intros _ Z;exfalso;exact (Bool.diff_true_false (eq_trans (eq_sym M) Z))]. }
 destruct (PipelinePulseStore.classify _ _ _ _ L E N0 F I K W) as [X|C].
 - right. exact (store K X).
 - left. apply (proj2 C). split;[|exact G].
   exact (proj1 (PipelineSv32Store.store25 _ _ _ _ L E N F I K)
     (proj2 (PipelineStoreFault.port _ _ _ _ L E N B K M) A)).
Qed.
Lemma control:PipelineBruBusyWitness.ambiguity env s j i -> stale \/ wrap.
Proof.
 intros (t&m&u&k&b&p&n&z&A&[U T]&G&O&B&[P Z]&Y&a&q&y&S0&J&_&_&Q&V&X&R&D&H).
 refine (execute_hit t _ k p z n a q (execute t m k b A _ B) _ Y Q V X R D H).
 - right. split;[exact O|exists u;auto].
 - lia.
Qed.
Theorem direct:word old 89879=0 -> IrqWinner.admits old -> PipelineDirect.direct old ->
 opcode env s j -> CsrIrq.taken old=false -> ~mismatch env s j ->
 PhysicalChecker.checked st \/ stale \/ wrap.
Proof.
 intros F I B O T H. unfold mismatch in H. fold old i x st in H. rewrite T in H.
 assert (G:~KnownMismatch.seip env s j i).
 { intro Y. exact (H (or_introl (proj1 (pin env s j init L E) Y))). }
 destruct O as [K|[K|[M X]]].
 - destruct (PipelineDualWitness.decide s j i) as [Z|Z].
   + right. exact (arithmetic (PipelineDualWitness.refine_collision _ _ _ _ L E N0 Z)).
   + left. exact (proj2 (PipelineDualChecker.direct _ _ _ _ L E N0 K (conj F (conj I B))
      (or_introl (or_intror (proj2 (PipelineDualWitness.exact_test _ _ _) Z)))) G).
 - assert (A:word st 215646=0) by (destruct (Z.eq_dec (word st 215646) 0);tauto).
   destruct (PipelineBruBusyWitness.classify _ _ _ _ L E N0 F I K B A G) as [D|Z].
   + now left.
   + right. exact (control Z).
 - assert (A:FaultData.aligned st).
   { unfold FaultData.aligned;cbv zeta. split;intro W;
      match goal with |- ?z=0 => destruct (Z.eq_dec z 0) as [Z|Z];[exact Z|exfalso;apply H;
       right;right;split;[tauto|unfold FaultData.aligned;cbv zeta;tauto]] end. }
   destruct X as [K|[K U]].
   + destruct (store_direct F I B M K A G) as [[D _]|D];[now left|now right].
   + destruct (PipelinePulseLoad.direct _ _ _ _ L E N0 F I K B M A G (U A)) as [D|Z].
     * now left.
     * right. exact (load K Z).
Qed.
End Step.
Theorem step init env s k:DutTrace.legal init env s k -> program env s k ->
 exception_free env s k -> PhysicalChecker.checked (fst(s k)) \/
 prior env s k stale \/ prior env s k wrap.
Proof.
 intros L P G. destruct k as [|j].
 - left. apply (Retirement.on_trace _ _ _ _ L). intros n J;discriminate.
 - destruct (Frame.at_edge _ _ _ _ L) as [d H].
   destruct (ReadTrace.active_dec _ _ H) as [B|B];[|left;exact (PhysicalGuard.disabled _ _ _ _ L B)].
   pose proof (proj1 (EdgeRetire.active_iff _ _ _ _ L) B) as E.
   specialize (P j eq_refl E). specialize (G j eq_refl E).
   destruct (independent env s j) eqn:U.
   + left. exact (regular _ _ _ _ L E P (or_intror U) G).
   + destruct (CsrIrq.taken (fst(s j))) eqn:T.
     * left. unfold mismatch in G. rewrite T in G.
       apply (proj2 (exact_step _ _ _ _ _ L E (interrupt env s j T))).
       intros [_ V]. exact (G V).
     * destruct (P T) as [[N [F I]] [D O]].
       destruct (direct _ _ _ _ L E N F I D O T G) as [C|[X|X]];[now left| |].
       -- right;left. exists j. exact (conj eq_refl (conj E (conj T (conj U X)))).
       -- right;right. exists j. exact (conj eq_refl (conj E (conj T (conj U X)))).
Qed.
Lemma earliest env s k:prior env s k wrap -> (55<k)%nat.
Proof.
 intros (j&J&_&_&_&a&q&T&_&_&_&(_&_&_&_&B&_)&_). lia.
Qed.
Lemma narrower env s k:prior env s k stale -> prior env s k mixed.
Proof.
 intros (j&J&E&T&U&a&q&A&Q&_&M).
 exists j. split;[exact J|]. refine (conj E (conj T (conj U _))).
 exists a,q. auto.
Qed.
End PipelineConsumer.
