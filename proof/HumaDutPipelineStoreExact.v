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
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutPriority HumaDutEdge.

From Huma Require Import HumaDutCsrEvent.

From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutFrontRetired HumaDutFrontTranslation HumaDutGprOrigin
 HumaDutGprOriginMatch HumaDutStqFastTypeQNoA HumaDutIrqWinner.

From Huma Require Import HumaDutNormalBank HumaDutPipelineLoadReport HumaDutCsrPathExact.
From Huma Require Import HumaDutChecker HumaDutNpcDeepLdFlush.
From Huma Require Import HumaDutPipelineStoreReport HumaDutPipelineStorePorts
 HumaDutPipelineStoreWindow HumaDutPipelineSv32Store HumaDutPipelineFetchReport
 HumaDutStqProtocol HumaDutStqFastTypeStore HumaDutPipelineWidth HumaDutOrdinaryEntry
 HumaDutFrame HumaDutLoadCore HumaDutNpcFetch HumaDutEdgeRetire HumaDutLoadDecode HumaDutSequential
 HumaDutPipelinePassive HumaDutPipelineWalk HumaDutPipelineLoadHazard HumaDutPipelineLoadGuarded.
From Huma Require Import HumaDutPipelineStoreFault HumaDutPipelineDirect HumaDutFaultData
 HumaDutKnownMismatch HumaDutStqStaMode HumaDutPipelineStoreResidency.
From Huma Require Import HumaDutPipelineStoreChecker HumaDutPipelineConsumer
 HumaDutPipelinePulseStore HumaDutPipelineWalkContract HumaDutPipelineZicsrWalk
 HumaDutWalkNextMode HumaDutWalkTrace HumaDutCsrIrq HumaDutLdEnable HumaDutTrapNextEpc.
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank0
  HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutEdgeRetire HumaDutCapture HumaDutCapture0 HumaDutCapture1 HumaDutCapture2
  HumaDutCapture3 HumaDutWb HumaDutWbSelect HumaDutStoreTrace HumaDutPc
  HumaDutCsrTrace HumaDutCsrEvent HumaStore LatestVisibleWrite.
From Huma Require Import HumaDutPriority HumaDutCommit HumaDutEdge HumaDutFrame
  HumaDutStoreDecode HumaDutStoreDecodeData HumaDutLoadAddress.
Import Bus Capture.
From Huma Require Import HumaDutStqTrace HumaDutStore HumaDutLoadCore.

From Huma Require Import HumaDutPipelineStoreReverse HumaDutPipelineStoreWalk HumaDutPipelineStoreMasks
 HumaDutStoreBus HumaDutStoreTrace HumaDutStore HumaDutGuard.
Module PipelineStoreExact.
Definition agree old st i :=
 let q:=StqTrace.qid old i in let w:=StoreDecode.size st in
 StqTrace.pa old q=LoadAddress.address st /\
 StqTrace.operand old q mod 2^w=StoreDecodeData.rs2 st mod 2^w.
Lemma unmask st x :
 Z.land (Z.lxor x (StoreDecodeData.candidate st)) (spec_mask (StoreDecode.size st))=0 ->
 x mod 2^(StoreDecode.size st)=StoreDecodeData.rs2 st mod 2^(StoreDecode.size st).
Proof.
 unfold StoreDecodeData.candidate. rewrite !StoreBus.mask. intro E.
 pose proof (proj1 (StoreDecode.width_range st)) as B.
 rewrite <- !Z.land_ones by lia. apply Z.bits_inj. intro n.
 pose proof (f_equal (fun y=>Z.testbit y n) E) as U. cbn beta in U.
 rewrite Z.bits_0,Z.land_spec,Z.lxor_spec,Z.land_spec in U.
 rewrite !Z.land_spec. destruct (Z.testbit x n),(Z.testbit (StoreDecodeData.rs2 st) n),(Z.testbit (Z.ones _) n);try reflexivity;discriminate U.
Qed.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis K:StqProtocol.stores (LoadHistory.key x)=true.


Let Act:=proj2 (EdgeRetire.active_iff _ _ _ _ L) E.
Lemma individual : PipelineStoreReport.safe env s j ->
 (PhysicalEvent.passes st 21 <-> StqTrace.pa old (StqTrace.qid old i)=LoadAddress.address st) /\
 (PhysicalEvent.passes st 23 <-> StqTrace.operand old (StqTrace.qid old i) mod 2^(StoreDecode.size st)=
    StoreDecodeData.rs2 st mod 2^(StoreDecode.size st)).
Proof.
 intro S0. destruct (proj1 (PipelineFetchReport.store25 _ _ _ _ L E N F I K)
    (proj2 (PipelineSv32Store.store25 _ _ _ _ L E N F I K) S0)) as (V&B&D).
 pose proof (PipelineStoreMasks.accepted _ _ _ _ L E N F I K V B D) as Fire.
 pose proof (eq_trans (proj1 (StqProtocol.fetch _ _ _ _ L Act)) Fire) as En.
 destruct (StoreDecode.trace _ _ _ _ L Act) as [G Z].
 destruct (Z En) as [R U]. rewrite En in G.
 pose proof (StoreDecodeData.trace _ _ _ _ L Act En) as Spec.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as H0.
 destruct (StqTrace.on_trace _ _ _ _ i (DutEdge.previous _ _ _ _ L) H0) as (_ & _ & _ & Pa & Val).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj2 (Priority.capture _ _ _ _ L _ _ st_addr_checked st_addr_ff)) as Addr.
 pose proof (proj2 (Priority.capture _ _ _ _ L _ _ st_data_checked st_data_ff)) as Data.
 change (DutTrace.signal st 103992 32 (prior old i st_addr st_addr_in)) in Addr.
 change (DutTrace.signal st 104048 32 (prior old i st_data st_data_in)) in Data.
 fold old st i in Pa,Val,H,G,R,U,Spec. rewrite Pa in Addr. rewrite Val in Data.
 assert (W:StoreTrace.low_signal st 100016 7 6 (StoreDecode.size st))
   by exact (ex_intro _ _ (conj U (Z.mod_small _ _ (StoreDecode.width_range st)))).
 assert (Run:LoadLogic.flag st 100103=true) by (unfold LoadLogic.flag,word;rewrite (proj2 G);reflexivity).
 pose proof (StoreTrace.low_read _ _ H 279 555 100016 7 6 _ ltac:(vm_compute;auto) ltac:(lia) W) as Size.
 split;split.
 - intro P. pose proof (PipelineStoreReverse.addr d st H Act Run _ Addr P) as Y.
     unfold word in Y. rewrite (proj2 R) in Y. exact Y.
 - intro X. apply (Frame.pass d st H 21 ltac:(lia)). intro. rewrite X in Addr.
     exact (StoreTrace.equal_nodes d st 103992 100104 32 _
       (Frame.read_at _ _ H 103992 32 105 93 _ ltac:(vm_compute;auto) Addr)
       (Frame.read_at _ _ H 100104 32 832 205 _ ltac:(vm_compute;auto) R)).
 - intro Q. apply unmask. exact (PipelineStoreReverse.data d st H Act Run _ _ _ Data Spec W (StoreBus.size_ok st) Q).
 - intro Y. apply (Frame.pass d st H 23 ltac:(lia)).
     exact (StoreTrace.store_data d st H _ _ _ Data Spec Size (StoreBus.size_ok st) (StoreBus.masked _ _ Y)).
Qed.
Lemma signals : PipelineStoreReport.safe env s j ->
 (PhysicalEvent.passes st 21 /\ PhysicalEvent.passes st 23 <-> agree old st i).
Proof.
 intro G. destruct (individual G) as [A D]. rewrite A,D. reflexivity.
Qed.
Theorem checker :
 PhysicalChecker.checked st <->
 PipelineStoreChecker.ready env s j /\ WalkMode.records old st i /\ agree old st i.
Proof.
 split.
 - intro C. destruct (PipelineStoreWalk.necessary _ _ _ _ L E N0 F I K C) as [D W].
   exact (conj D (conj W (proj1 (signals (proj1 D))
     (conj (TrapNextEpc.port st 21 ltac:(lia) C) (TrapNextEpc.port st 23 ltac:(lia) C))))).
 - intros [[D G] [W M]].
   destruct (proj2 (signals D) M) as [P Q].
   refine (proj2 (CsrPathExact.all_ports _ _ _ _ L E
     (PipelineStoreChecker.common _ _ _ _ L E N0 F I K D) _ (or_introl W)) G).
   intros n R. destruct (Nat.eq_dec n 21) as [->|J];[exact P|].
   destruct (Nat.eq_dec n 23) as [->|Y];[exact Q|].
   destruct D as (V&A&T). exact (PipelineSv32Store.priority _ _ _ _ L E N F I K n V A T R
      ltac:(intros;lia) ltac:(intros;lia)).
Qed.
End Report.
End PipelineStoreExact.
