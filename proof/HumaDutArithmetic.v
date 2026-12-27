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
Module Arithmetic.
Import Sequential GprPositiveLookup.
Definition alu op := op=51 \/ op=19 \/ op=23 \/ op=55.
Lemma code x : encoding x -> alu (x mod 128).
Proof. unfold encoding,legal,alu. tauto. Qed.
Lemma ordinary x : encoding x -> SeqFetch.ordinary x.
Proof.
 intro K. pose proof (code _ K) as A. unfold alu in A.
 unfold SeqFetch.ordinary. rewrite <- SeqFetch.key_low,NormalBank.low.
 split;[intros ->;cbn in A;lia|]. split;[intros ->;cbn in A;lia|]. lia.
Qed.
Lemma idle x : encoding x ->
 LoadHistory.loads (LoadHistory.key x)=false /\ StqProtocol.stores (LoadHistory.key x)=false.
Proof.
 intro K. pose proof (code _ K) as A. rewrite <- NormalBank.low in A.
 unfold alu in A. unfold LoadHistory.loads,StqProtocol.stores.
 rewrite !orb_false_iff,!Z.eqb_neq. repeat split; intros B;rewrite <- B in A;cbn in A;lia.
Qed.
Definition normal env s j i :=
 let old:=fst (s j) in let st:=fst (s (S j)) in
 LdEnable.trap old=false /\ word st 208728=0 /\ word st 99521=0 /\
 word old 89879=0 /\ (exists k,MatchSource.provenance_at env s j i=MatchFront.Sent k) /\
 encoding (fetch env s j i) /\ MatchRobPath.agreement env s j i /\
 GprOriginCommit.consistent env s j i.
Definition value_ok env s j i :=
 let x:=fetch env s j i in bitSlice x 7 12<>0 ->
 UValue.write (fst (s (S j))) x (Capture.prior (fst (s j)) i pc pc_in)=
 Some (ExLoadReplay.read s j i).
Section Report.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst (s (S j)).
Let old:=fst (s j).
Let i:=Slots.slot (env (S j)).
Hypothesis L:DutTrace.legal start env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis C:normal env s j i.
Lemma active : PhysicalGuard.active st.
Proof. exact (proj2 (EdgeRetire.active_iff _ _ _ _ L) E). Qed.
Lemma facts : CsrIrq.arbitration old st /\ LoadDecode.accepted st=true /\
 PhysicalChecker.matching old st i /\ MatchReplay.dispatched s j i=fetch env s j i.
Proof.
 destruct C as (T & X & Y & F & B & S0 & A & _).
 apply orb_false_iff in T as [D N].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (LdStep.irq d st H active) as G.
 change (word st 208728=0) in X. change (word st 99521=0) in Y.
 assert (R:LoadDecode.accepted st=true).
 { unfold LoadDecode.accepted,flag. rewrite X,(NpcFetch.normal_fetch d st H active X Y). reflexivity. }
 pose proof (proj2 (MatchRobPath.reduction _ _ _ _ L E) A) as M.
 split.
 - unfold CsrIrq.arbitration. rewrite <- G. unfold flag. rewrite X,Y. exact (conj D (fun _=>N)).
 - refine (conj R (conj M _)).
   exact (proj1 (MatchSource.reduce_match _ _ _ _ L E) M (or_intror R)).
Qed.

Lemma common : NormalBank.common old st i (fetch env s j i).
Proof.
 destruct facts as (D & B & M & _).
 destruct C as (T & _ & _ & F & _ & Op & _).
 pose proof (code _ Op) as K. fold i in K. unfold alu in K.
 refine (conj T (conj F (conj _ (conj _ (conj D (conj B M))))));lia.
Qed.
Lemma controls : Npc.ctl old i=false /\ Npc.ty old i<>18.
Proof.
 destruct C as (_ & _ & _ & _ & _ & Op & _ & K).
 apply (StqFastTypeAlu.normal _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L)) E K).
 destruct facts as (_ & _ & _ & D). rewrite D. exact (code _ Op).
Qed.
Lemma memory : MemStep.contract s j i.
Proof.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 destruct C as (T & _ & _ & _ & _ & Op & _ & K). pose proof (proj2 controls) as U.
 destruct facts as (_ & _ & _ & D).
 pose proof (StqFastTypeNormal.exact_codes _ _ _ _ i L I E T K) as [S0 L0].
 rewrite D in S0,L0.
 pose proof (code _ Op) as A. fold i in A. unfold alu in A.
 assert (N:fst (SqNextReplay.selected s j i)<>6) by (rewrite S0;lia).
 assert (B:fst (SqNextReplay.selected s j i)<>5) by (rewrite L0;lia).
 change (Npc.ty old i<>18) in U.
 pose proof (proj1 (SqNextReplay.event _ _ _ _ i L E)) as Eq. fold old in Eq.
 rewrite Eq in U.
 refine (StqFastOrigin.reduce _ _ _ _ i L I E _).
 unfold StqFastOrigin.contract. cbv zeta. rewrite D.
 destruct (idle _ Op) as [R W]. fold i in R,W.
 rewrite R,W,(proj2 (Z.eqb_neq _ _) B),(proj2 (Z.eqb_neq _ _) N).
 split;[split;[reflexivity|contradiction]|].
 split;[split;[reflexivity|contradiction]|contradiction].
Qed.

Theorem priority n :
 (17<=n<=24 \/ 62<=n<=70)%nat ->
 ((69<=n)%nat -> value_ok env s j i) -> PhysicalEvent.passes st n.
Proof.
 intros R Data. destruct facts as (Arb & Acc & M & D).
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 destruct C as (T & X0 & Y0 & F & B & Op & A & K).
 destruct R as [W|W].
 - destruct (Nat.eq_dec n 24) as [->|J].
   + refine (Sequential.property24 _ _ _ _ L _). intro.
     split;[|exact (ordinary _ Op)].
     exact (conj X0 (conj Y0 (conj F (conj (proj1 controls) B)))).
   + destruct (proj1 (MemStep.equivalent _ _ _ _ L active Arb (fun _=>M) T) memory) as [Ld Sq].
     assert (Classes:In n [17;19;20]%nat \/ In n [18;21;22;23]%nat) by (cbn;lia).
     destruct Classes as [P|P].
     * refine (LoadHistory.trace _ _ _ _ L _ n P). intro.
       destruct (LoadTrace.columns st i I) as [X [Y Z]].
       change (LoadHistory.history_ok st i). unfold LoadHistory.history_ok.
       rewrite <- X, <- Y, <- Z, (Capture.previous _ _ _ _ _ _ _ L ld_en_ff),
        (Capture.previous _ _ _ _ _ _ _ L ld_addr_ff), (Capture.previous _ _ _ _ _ _ _ L ld_width_ff).
       exact (LdRefine.on_trace _ _ _ _ L E Arb (fun _=>Ld)).
     * pose proof (SqNormal.refine _ _ _ _ _ L I (proj2 (proj2 E)) T Sq) as U.
       exact (StoreBus.step _ _ _ _ L active (Upstream.store _ _ _ _ L active M Arb (fun _=>U)) n P).

 - refine (GprArithmetic.all _ _ _ _ _ L W _). intros _ R.
   pose proof (GprOriginCommit.dispatched _ _ _ _ i L I E K) as J.
   fold old st i. rewrite <- J,D.
   apply orb_false_iff in T as [_ S0].
   refine (conj M (conj (conj S0 (conj _ Acc)) (conj Op Data))).
   change (word st 208728=0) in X0. change (word st 99521=0) in Y0.
   unfold ResultRd.trapped,flag. now rewrite X0,Y0.
Qed.
Theorem checker : value_ok env s j i ->
 Refinement.translation env s j i ->
 (CsrRoute.terminal st i=true -> CsrNormalMasks.changed (env j) old=false) ->
 PhysicalChecker.checked st.
Proof.
 intro V. exact (NormalBank.checker _ _ _ _ L E common (fun n N=>priority n N (fun _=>V))).
Qed.
End Report.
End Arithmetic.
