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
From Huma Require Import HumaDutPipelineStoreBefore HumaDutPipelineStoreMasks.
From Huma Require Import HumaDutPipelineStoreSample.
From Huma Require Import HumaDutPipelineStoreBase.
Module PipelineStoreLocal.
Import StqProtocol PipelineStoreStrobe.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let q:=StqTrace.qid old i.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Hypothesis T:LdEnable.trap old=false.
Hypothesis K:StqProtocol.stores (LoadHistory.key x)=true.
Lemma N:StqFastTypeQNoA.rv32im s j. Proof. intros a b U;apply N0;lia. Qed.
Let F:=PipelineRegular.store_quiet _ _ _ _ L E N0 T K.
Definition conditions:=~PipelineIrqAdmits.missed old /\ PipelineStoreReport.safe env s j /\
 PipelineStoreBefore.conditions env s j.
Lemma iff_conditions:PipelineStoreBundle.conditions env s j <-> conditions.
Proof.
 split;intros (M&D&Q);refine (conj M (conj D _)).
   - apply (proj1 (PipelineStoreBefore.exact _ _ _ _ L E N0 F (proj2 (PipelineIrqAdmits.exact _) M) K D)).
   exact (proj1 (PipelineStoreSplit.exact _ _ _ _ L E N0 F (proj2 (PipelineIrqAdmits.exact _) M) K D) Q).
 - apply (proj2 (PipelineStoreBefore.exact _ _ _ _ L E N0 F (proj2 (PipelineIrqAdmits.exact _) M) K D)) in Q.
   exact (proj2 (PipelineStoreSplit.exact _ _ _ _ L E N0 F (proj2 (PipelineIrqAdmits.exact _) M) K D) Q).
Qed.
Theorem exact:PipelineStoreBundle.ports s j <-> conditions.
Proof. exact (iff_trans (PipelineStoreBundle.exact _ _ _ _ L E N0 T K) iff_conditions). Qed.
Theorem lanes:conditions -> PipelineStoreReport.lanes env s j.
Proof. intro C. exact (PipelineStoreBundle.lanes _ _ _ _ L E N0 T K (proj2 iff_conditions C)). Qed.
Definition retired_lanes:=
 let w:=PipelineStoreBefore.width env s j in
 let off:=PipelineStoreBefore.pa env s j mod 4 in
 DutTrace.signal st 103987 1 1 /\ DutTrace.signal st 104019 6 w /\
 StqFastOutputs.mask old i=HumaStore.spec_mask w /\
 StqFastOutputs.full old i=StqFastOutputs.strb old i /\
 StqFastOutputs.strb old i=Z.shiftl (Z.ones (w/8)) off /\
 StqFastOutputs.aligned_data old i=
 Z.shiftl (Z.land (PipelineStoreBefore.operand env s j) (HumaStore.spec_mask w)) (8*off).
Theorem outputs:conditions -> PipelineStoreReport.lanes env s j /\ retired_lanes.
Proof.
 intro C. split;[exact (lanes C)|].
 destruct (lanes C) as (U&Mask&Both&Strb&Data).
 destruct C as (M&D&_).
 destruct (PipelineStoreBefore.fields _ _ _ _ L E N0 F (proj2 (PipelineIrqAdmits.exact _) M) K D)
   as (A&W&R).
 destruct Mask as (_&_&_&Width&_&Bits&_).
 unfold raw_key in Width,Bits,Strb.
 rewrite (PipelineStoreMasks.raw _ _ _ _ L E N) in Width,Bits,Strb.
 unfold retired_lanes;cbv zeta.
 refine (conj U (conj Width (conj Bits (conj Both (conj _ _))))).
 - rewrite A in Strb. exact Strb.
 - rewrite A,R,Bits in Data. exact Data.
Qed.
Definition address_ok:=~PipelineStoreBase.harmful env s j.
Definition data_ok:=PipelineStoreSample.check env s j.
Lemma arbitration:CsrIrq.arbitration old st <->
   ~PipelineIrqAdmits.missed old /\ PipelineStoreReport.safe env s j.
Proof. split.
   - intro A. pose proof (proj1 (IrqExact.presence_iff _ _ _ _ _ L E) (proj1 A)) as I.
     exact (conj (proj1 (PipelineIrqAdmits.exact _) I)
       (proj1 (PipelineSv32Store.store25 _ _ _ _ L E N F I K)
         (proj1 (proj2 (PipelineTrapEvent.arbitration _ _ _ _ L E) A)))).
   - intros [M D]. pose proof (proj2 (PipelineIrqAdmits.exact _) M) as I.
     exact (proj1 (PipelineTrapEvent.arbitration _ _ _ _ L E)
       (conj (proj2 (PipelineSv32Store.store25 _ _ _ _ L E N F I K) D)
         (proj2 (proj2 (PipelineTrapEvent.pair _ _ _ _ L E))
           (proj2 (IrqExact.presence_iff _ _ _ _ _ L E) I)))).
Qed.
Lemma restrict:(PipelineStoreSplit.sta_hit env s j -> CsrIrq.arbitration old st) ->
 PipelineStoreBefore.conditions env s j -> address_ok /\ data_ok.
Proof.
 intros Arb [A D]. split.
 { intro Bad. pose proof (PipelineStoreBase.changed _ _ _ Bad) as C.
   destruct (proj1 arbitration (Arb (PipelineStoreSample.original _ _ _ C))) as [M Safe].
   pose proof (proj2 (PipelineIrqAdmits.exact _) M) as I.
   exact (proj1 (PipelineStoreBase.exact _ _ _ _ L E N0 F I K Safe)
     (proj1 (PipelineStoreSample.address _ _ _ _ L E N0 F I K Safe) A) Bad). }
 exact (proj1 (PipelineStoreSample.exact _ _ _ _ L E N0) D).
Qed.
Lemma recover:CsrIrq.arbitration old st -> address_ok /\ data_ok -> PipelineStoreBefore.conditions env s j.
Proof.
 intros Arb [A D]. destruct (proj1 arbitration Arb) as [M Safe].
 pose proof (proj2 (PipelineIrqAdmits.exact _) M) as I.
 exact (conj (proj2 (PipelineStoreSample.address _ _ _ _ L E N0 F I K Safe)
    (proj2 (PipelineStoreBase.exact _ _ _ _ L E N0 F I K Safe) A))
    (proj2 (PipelineStoreSample.exact _ _ _ _ L E N0) D)).
Qed.
Definition bytes off:=
 let w:=PipelineStoreBefore.width env s j in
 StqFastOutputs.full old i=StqFastOutputs.strb old i /\
 StqFastOutputs.strb old i=Z.shiftl (Z.ones (w/8)) off /\
 (PhysicalEvent.passes st 23 <->
  StqFastOutputs.aligned_data old i=
    Z.shiftl (Z.land (PipelineStoreBefore.operand env s j) (HumaStore.spec_mask w)) (8*off)).
Lemma shift a b off:0<=off ->
 (a=b <-> Z.shiftl a off=Z.shiftl b off).
Proof.
 intro H. rewrite !Z.shiftl_mul_pow2 by lia. pose proof (Z.pow_pos_nonneg 2 off ltac:(lia) H).
 split;intro Z;[now rewrite Z|nia].
Qed.
Lemma lanes_individual (I:IrqWinner.admits old) (D:PipelineStoreReport.safe env s j):
 (HumaStore.aligned (StqTrace.func old q) (StqTrace.pa old q mod 4) -> bytes (StqTrace.pa old q mod 4)) /\
 (PhysicalEvent.passes st 21 -> bytes (PipelineStoreBefore.pa env s j mod 4)).
Proof.
 destruct (PipelineStoreExact.individual _ _ _ _ L E N0 F I K D) as [A V].
 destruct (PipelineStoreBefore.fields _ _ _ _ L E N0 F I K D) as (Addr&W&R).
 destruct (PipelineStoreControl.retired _ _ _ _ L E N0 T K) as (_&Masks&Out).
 destruct Masks as (_&_&_&_&_&_&Strobes).
 unfold raw_key in Strobes. rewrite (PipelineStoreMasks.raw _ _ _ _ L E N) in Strobes.
 fold old i q in A,V,Strobes,Out. rewrite Addr in A. rewrite W,R in V.
 assert (U:HumaStore.aligned (StqTrace.func old q) (StqTrace.pa old q mod 4) ->
    bytes (StqTrace.pa old q mod 4)).
 { intro B. destruct (Strobes B) as [Full Strb].
   unfold bytes;cbv zeta. split;[exact Full|]. split;[exact Strb|].
   assert (M:HumaStore.spec_mask (PipelineStoreBefore.width env s j)=
      Z.ones (PipelineStoreBefore.width env s j)).
   { assert (Q:forall op,HumaStore.spec_mask (bits op)=Z.ones (bits op)) by (intro op;unfold bits;destruct (8227=?op),(4131=?op);reflexivity). apply Q. }
   refine (iff_trans V _). rewrite (Out B),M,Z.land_ones by
     (assert (Q:forall op,0<=bits op) by (intro op;unfold bits;destruct (8227=?op),(4131=?op);lia);apply Q).
   apply shift. pose proof (Z.mod_pos_bound (StqTrace.pa old q) 4 ltac:(lia)). lia. }
 split;[exact U|]. intro P. pose proof (proj1 A P) as Eq.
 pose proof (PipelineStoreStrobe.alignment _ _ _ _ L E N F I K
    (proj2 (PipelineSv32Store.store25 _ _ _ _ L E N F I K) D)) as B.
 rewrite <-Eq. apply U. rewrite Eq,<-Addr. exact B.
Qed.
Definition checks:=
 (PipelineStoreBundle.ports s j <-> CsrIrq.arbitration old st /\ address_ok /\ data_ok) /\
 (CsrIrq.arbitration old st ->
   (PhysicalEvent.passes st 21 <-> address_ok) /\
   (PhysicalEvent.passes st 23 <-> data_ok) /\
   (forall n,(17<=n<=26 \/ 62<=n<=70)%nat -> n<>21%nat -> n<>23%nat -> PhysicalEvent.passes st n) /\
   (HumaStore.aligned (StqTrace.func old q) (StqTrace.pa old q mod 4) -> bytes (StqTrace.pa old q mod 4)) /\
   (PhysicalEvent.passes st 21 -> bytes (PipelineStoreBefore.pa env s j mod 4)) /\
   (address_ok -> data_ok -> PipelineStoreReport.lanes env s j /\ retired_lanes)).
Lemma individual:checks.
Proof.
 pose proof arbitration as R.
 split.
 { rewrite exact. split.
   - intros (M&D&H). exact (conj (proj2 R (conj M D)) (restrict (fun _=>proj2 R (conj M D)) H)).
   - intros [A H]. destruct (proj1 R A) as [M D]. exact (conj M (conj D (recover A H))). }
 intro A. destruct (proj1 R A) as [M D]. pose proof (proj2 (PipelineIrqAdmits.exact _) M) as I.
 destruct (PipelineStoreBefore.fields _ _ _ _ L E N0 F I K D) as (Addr&W&Payload).
 destruct (PipelineStoreSplit.individual _ _ _ _ L E N0 F I K D) as [Sta Std].
 unfold PipelineStoreSplit.address in Sta. unfold PipelineStoreSplit.data in Std.
 rewrite Addr in Sta. rewrite W,Payload in Std.
 split;[exact (iff_trans Sta (iff_trans (PipelineStoreSample.address _ _ _ _ L E N0 F I K D) (PipelineStoreBase.exact _ _ _ _ L E N0 F I K D)))|]. split;[exact (iff_trans Std (PipelineStoreSample.exact _ _ _ _ L E N0))|]. split.
 - intros n B U V. destruct (proj2 (PipelineTrapEvent.arbitration _ _ _ _ L E) A) as [P Q].
   destruct (Nat.eq_dec n 25) as [->|X];[exact P|].
   destruct (Nat.eq_dec n 26) as [->|Y];[exact Q|].
   destruct D as (Ft&Al&Pr).
   exact (PipelineSv32Store.priority _ _ _ _ L E N F I K n Ft Al Pr ltac:(lia)
     ltac:(contradiction) ltac:(contradiction)).
 - destruct (lanes_individual I D) as [Local Expected].
   split;[exact Local|]. split;[exact Expected|]. intros StaOk StdOk. exact (outputs (conj M (conj D (recover A (conj StaOk StdOk))))).
Qed.
End Report.
End PipelineStoreLocal.
