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

From Huma Require Import HumaDutSequential HumaDutGprPermit HumaDutGprOriginLink HumaDutGprOriginMatch.


From Huma Require Import HumaDutGrant HumaDutBankRead HumaDutCsrRead HumaDutLdEnable
 HumaDutModeNext HumaDutModeNextFlush HumaDutModeStep HumaDutTrapAgreement HumaDutTrapCases HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrSlots0 HumaDutCsr HumaDutModePolicy HumaDutCsrNormalMasks HumaDutCsrNormalFinal HumaDutCsrNormalInject HumaDutModeEvent HumaDutCsrAlias HumaDutBankRef HumaDutCsrReadonly HumaDutCsrSlots1 HumaDutCsrCommands HumaDutTransactions HumaDutCsrNormalMisaLink HumaDutCsrNormalPins HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4 HumaDutStoreRetirement HumaDutFenceNextEntry HumaDutFenceNextDenied HumaDutFence.
From Huma Require Import HumaDutFenceNextSlot HumaDutNormalBank HumaDutCsrPathExact HumaDutPipelineSeipPassive.
From Huma Require Import HumaDutPipelineFenceCsr HumaDutPipelineWidth HumaDutFenceNextControl
 HumaDutRobDoneGrant HumaDutRobDoneSpan HumaDutWbBase HumaDutSeip HumaDutStqFastTypeQNoA.
From Huma Require Import HumaDutPipelinePassiveBank HumaDutPipelineSeipSurvivor
 HumaDutPipelineSeipRegister HumaDutPipelineSeipKnownBus HumaDutPipelineSeipOff
 HumaDutCsrPathRequest HumaDutCsrPathField HumaDutCsrPathHead HumaDutCsrPathCommit.
From Huma Require Import HumaDutPipelineZicsrRead HumaDutPipelineFenceNext HumaDutPipelineFenceRvc
 HumaDutMatchFtqLogic HumaDutEpcTrace HumaDutRedirect HumaDutNpcRob HumaDutLdStep.
From Huma Require Import HumaDutCsrPathMarkAddress.
From Huma Require Import HumaDutPipelineZicsrAddress HumaDutPipelineZicsrProducer
 HumaDutCsrPathReadFamily HumaDutCsrNormalReadResult HumaDutCsrPathGpr HumaDutCsrPathDenied
 HumaDutCsrNormalImmediate HumaDutArbReplay HumaDutUValue HumaDutRobDonePhysical
 HumaDutPipelineSeipProgress.
From Huma Require Import HumaDutPipelineZicsrValue HumaDutPipelineSeipBundle HumaDutCsrPathBundle
 HumaDutCsrPathRoute HumaDutCsrPathBank HumaDutBankStep HumaDutBankPins HumaDutCsrNormalBank
 HumaDutCsrPathZicsr HumaDutCsrPrecise HumaDutCsrExact HumaDutCsrPins HumaDutStatusRoute
 HumaDutCsrPathTerminal HumaDutCsrNormalRead HumaEmbed.
From Huma Require Import HumaDutPipelineZicsrWrite HumaDutCsrWrite HumaDutCsrPathBank.
From Huma Require Import HumaDutPipelineZicsrSideIrq HumaDutPipelineZicsrGrant
 HumaDutCsrPathPacket HumaDutCsrNormalPort HumaDutCsrPathWrite.

From Huma Require Import HumaDutPipelineZicsrLink HumaDutPipelineZicsrPrior HumaDutCsrPathSource HumaDutCsrNormalData HumaDutCsrNormalAligned.

From Huma Require Import HumaDutPipelineZicsrModify HumaDutBankDut.

From Huma Require Import HumaDutPipelineZicsrBankValue HumaDutPipelineZicsrMiDeleg HumaDutPipelineZicsrMeDeleg HumaDutPipelineZicsrDelegRead
 HumaDutCsrPathReadValue HumaDutCsrPathHeld HumaDutTrapNextIrq HumaDutIrqDeleg HumaDutIrqCapture.
From Huma Require Import HumaDutPipelineZicsrVector.
From Huma Require Import HumaDutPipelineZicsrRaw.
Module PipelineZicsrWideBank.
Import PhysicalEvent.
Definition same old a u :=
 (a=0x301 -> word old 323818=word old 235483) /\
 (a=0xf14 -> word old 323818=word old 235482) /\
 (a=0x340 \/ a=0x105 \/ a=0x140 \/ a=0x180 -> word old 323818=u) /\
 (a=0x305 -> word old 323818=PipelineZicsrVector.masked (word old 235475) u) /\
 (a=0x302 -> word old 323818=Z.lor (Z.land (word old 235492) 0xffff4400) (Z.land u 0xbbff)) /\
 (a=0x303 -> Z.land (word old 323818) 0x222=Z.land u 0x222).
Lemma missing n a : Unimplemented.address n=Some a -> ~ In a PipelineSeipKnownBus.addresses.
Proof.
 assert (F:forallb (fun k=>match Unimplemented.address k with
  | Some x => negb (existsb (Z.eqb x) PipelineSeipKnownBus.addresses) | None=>true end) (seq 0 62)=true)
   by (vm_compute;reflexivity).
 intros E I. assert (B:(n<62)%nat).
 { destruct (le_dec 62 n);[|lia]. replace n with (62+(n-62))%nat in E by lia. discriminate. }
 pose proof (proj1 (forallb_forall _ _) F n (proj2 (in_seq 62 0 n) ltac:(lia))) as P. cbn beta in P.
 rewrite E in P. apply negb_true_iff in P. assert (Z:existsb (Z.eqb a) PipelineSeipKnownBus.addresses=true)
 by (apply existsb_exists;exists a;split;[exact I|apply Z.eqb_refl]). congruence.
Qed.
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst (s (S j)).
Let old:=fst (s j).
Let i:=Slots.slot (env (S j)).
Hypothesis L:DutTrace.legal start env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis T:LdEnable.trap old=false.
Hypothesis Arb:CsrIrq.arbitration old st.
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis K:CsrPathRequest.candidate x=true.
Hypothesis A:In (bitSlice x 20 32) PipelineSeipKnownBus.addresses.


Hypothesis W:CsrPathRequest.write x=true.
Let Active:=StoreRetirement.active _ _ _ _ L E.
Let a:=bitSlice x 20 32.
Let u:=CsrNormalData.modify st.
Section Core.
Let Both:forall b,BankRef.enabled st b=(a=?b) /\ CsrReadonly.write old b=(a=?b):=PipelineZicsrRaw.both _ _ _ _ L E N T Arb K A W.
Lemma address : word st 216475=a.
Proof.
 pose proof (proj1 (Both a)) as D.
 rewrite Z.eqb_refl in D. unfold BankRef.enabled in D. rewrite !andb_true_iff,Z.eqb_eq in D. tauto.
Qed.
Lemma pair : (passes st 28 /\ passes st 32 <->
 (a=0x301 -> word old 323818=word old 235483) /\
 (a=0xf14 -> word old 323818=word old 235482)).
Proof.
 pose proof (CsrPrecise.readonly _ _ _ _ L Active) as R. fold st old in R.
 rewrite R. unfold CsrRoute.lane. fold i.
 pose proof (PipelineZicsrModify.terminal _ _ _ _ L E N T K A) as Z. fold st i in Z.
 unfold CsrWrite.hold. rewrite Z,(proj2 (Both 0x301)),(proj2 (Both 0xf14)),!Z.eqb_eq. tauto.
Qed.
Lemma actual n c : (27<=n<=61)%nat ->
 PhysicalCsr.registered n=Some (BankPins.cs c) ->
 BankPins.lookup n=Some c ->
 (passes st n <-> (a=BankPins.addr c -> BankPins.dut_value old c=BankRef.candidate st (BankPins.operands c))).
Proof.
 intros R F B.
 destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 destruct (DutEdge.at_edge _ _ _ _ L) as (p&P&U).
 destruct (Slots.on_trace _ _ _ _ L) as [Bound Sel].
 pose proof (PhysicalCsr.validated _ _ F) as Y.
 rewrite (CsrPrecise.exact_value _ _ H _ _ i Active R Y Bound (Sel _ (proj1 Y))).
 pose proof (CsrWrite.same _ _ _ _ (BankPins.references _ _ B d st H Active)) as G.
 pose proof (BankDut.captured _ _ B p old st P U) as T0.
 pose proof (PipelineZicsrModify.terminal _ _ _ _ L E N T K A) as Z.
 destruct (Both (BankPins.addr c)) as [E0 D0].
 fold old st i x in Z,E0,D0. unfold CsrRoute.sampled,BankPins.spec_value in *.
 rewrite Z,T0,G,E0,D0. destruct (Z.eqb_spec a (BankPins.addr c)).
 - split;[auto|intro D1;auto].
 - split;[intros _ D1;contradiction|reflexivity].
Qed.
Lemma plain n c : (27<=n<=61)%nat ->
 PhysicalCsr.registered n=Some (BankPins.cs c) ->
 BankPins.lookup n=Some c -> CsrNormalBank.shared n=true ->
 (passes st n <-> (a=BankPins.addr c -> word old 323818=u)).
Proof.
 intros R F B S0. rewrite (actual n c R F B).
 destruct (CsrNormalBank.shape _ _ S0 B) as (_&_&Y&Z).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 unfold BankPins.dut_value. rewrite Y,Z,(CsrNormalData.plain d st H). reflexivity.
Qed.
Lemma vector : (passes st 35 <-> (a=0x305 ->
 word old 323818=PipelineZicsrVector.masked (word old 235475) u)).
Proof.
 rewrite (actual 35%nat BankPins.csr35 ltac:(lia) eq_refl eq_refl).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 rewrite (PipelineZicsrVector.mtvec_data d st H). pose proof (PipelineZicsrVector.previous _ _ _ _ L) as Prev. fold st old in Prev. rewrite Prev.
 reflexivity.
Qed.
Lemma medeleg : (passes st 42 <-> (a=0x302 ->
 word old 323818=Z.lor (Z.land (word old 235492) 0xffff4400) (Z.land u 0xbbff))).
Proof.
 rewrite (actual 42%nat BankPins.csr42 ltac:(lia) eq_refl eq_refl).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (DutEdge.at_edge _ _ _ _ L) as (p&P&U).
 assert (S:word st 232769=word old 235492) by exact (CsrPathReadValue.captured _ _ _ CsrPathHeld.MEDeleg P U).
 rewrite (PipelineZicsrMeDeleg.value d st H),S. reflexivity.
Qed.
Lemma mideleg : (passes st 43 <-> (a=0x303 ->
 Z.land (word old 323818) 0x222=Z.land u 0x222)).
Proof.
 rewrite (actual 43%nat BankPins.csr43 ltac:(lia) eq_refl eq_refl).
 destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 pose proof (DutEdge.previous _ _ _ _ L) as P. destruct (Frame.at_edge _ _ _ _ P) as [b B]. fold old in B.
 assert (V:IrqDeleg.valid old).
 { unfold old. pose proof (CsrPathCommit.positive _ _ _ _ L E) as Nonzero.
   destruct j;[contradiction|exact (IrqDeleg.reachable _ _ _ _ P)]. }
 destruct (IrqSample.captured _ _ _ _ L) as (_&_&_&C). fold old st in C.
 rewrite (PipelineZicsrMiDeleg.value d st H _ (eq_trans C (eq_sym V))).
 pose proof (TrapNextIrq.mid_drive b old B V) as Drive.
 pose proof (ReadRoute.bit_value _ _ _ _ (proj2 (proj2 (TrapNextIrq.gates b old B)))) as G.
 unfold TrapNextIrq.delegates,TrapNextIrq.payload in Drive.
 rewrite (IrqDeleg.update b old B),G in Drive. unfold TrapNextIrq.dw in Drive.
 rewrite (proj2 (Both 0x303)) in Drive.
 change ((a=0x303 -> word old 57389=Z.land u 0x222) <-> (a=0x303 -> Z.land (word old 323818) 0x222=Z.land u 0x222)).
 split;intros D X;rewrite X in Drive;specialize (D X);change (word old 57389=Z.land (word old 323818) 0x222) in Drive.
 - exact (eq_trans (eq_sym Drive) D).
 - exact (eq_trans Drive D).
Qed.
Lemma ports n c: BankPins.lookup n=Some c ->
 n=34%nat \/ n=35%nat \/ n=42%nat \/ n=43%nat \/ n=46%nat \/ n=52%nat \/ n=53%nat.
Proof. clear. repeat first [discriminate|destruct n]. all:intro;auto 8. Qed.
Lemma core : (forall n,BankRead.checked n -> passes st n) <-> same old a u.
Proof.
 pose proof (plain 34%nat BankPins.csr34 ltac:(lia) eq_refl eq_refl eq_refl) as P34.
 pose proof (plain 46%nat BankPins.csr46 ltac:(lia) eq_refl eq_refl eq_refl) as P46.
 pose proof (plain 52%nat BankPins.csr52 ltac:(lia) eq_refl eq_refl eq_refl) as P52.
 pose proof (plain 53%nat BankPins.csr53 ltac:(lia) eq_refl eq_refl eq_refl) as P53.
 split.
 - intro Q. unfold same.
   destruct (proj1 pair (conj (Q 28%nat ltac:(unfold BankRead.checked;lia))
    (Q 32%nat ltac:(unfold BankRead.checked;lia)))) as [H1 H2].
   split;[exact H1|]. split;[exact H2|]. split.
   + intros [X|[X|[X|X]]].
     * exact (proj1 P34 (Q 34%nat ltac:(unfold BankRead.checked;lia)) X).
     * exact (proj1 P46 (Q 46%nat ltac:(unfold BankRead.checked;lia)) X).
     * exact (proj1 P52 (Q 52%nat ltac:(unfold BankRead.checked;lia)) X).
     * exact (proj1 P53 (Q 53%nat ltac:(unfold BankRead.checked;lia)) X).
   + split;[exact (proj1 vector (Q 35%nat ltac:(unfold BankRead.checked;lia)))|].
     split;[exact (proj1 medeleg (Q 42%nat ltac:(unfold BankRead.checked;lia)))|
       exact (proj1 mideleg (Q 43%nat ltac:(unfold BankRead.checked;lia)))].
 - intros (H1&H2&H3&H4&H5&H6) n B.
   destruct (BankRead.classify n B) as [Y|[->|[->|[[b U]|[c [F R]]]]]].
   + exact (HumaEmbed.identity_ports _ _ _ _ _ L Y).
   + exact (proj1 (proj2 pair (conj H1 H2))).
   + exact (proj2 (proj2 pair (conj H1 H2))).
   + refine (proj2 (CsrExact.exact_bank _ _ _ _ L Active) _ n b U).
     intros m z D Sig. exfalso. apply (missing _ _ D).
     assert (Eq:word st 216475=z) by (unfold st,word;rewrite (proj2 Sig);reflexivity).
     rewrite <-Eq,address. exact A.
   + destruct (ports n c F) as [->|[->|[->|[->|[->|[->| ->]]]]]].
     * exact (proj2 P34 (fun X=>H3 (or_introl X))).
     * exact (proj2 vector H4).
     * exact (proj2 medeleg H5).
     * exact (proj2 mideleg H6).
     * exact (proj2 P46 (fun X=>H3 (or_intror (or_introl X)))).
     * exact (proj2 P52 (fun X=>H3 (or_intror (or_intror (or_introl X))))).
     * exact (proj2 P53 (fun X=>H3 (or_intror (or_intror (or_intror X))))).
Qed.
End Core.
Definition agrees old a:=same old a (PipelineZicsrRaw.result old).
Theorem all : bitSlice (word st 232775) 30 32=2 ->
 ((forall n,BankRead.checked n -> passes st n) <-> agrees old a).
Proof.
 intro Wide. rewrite core. unfold agrees,u.
 pose proof (PipelineZicsrRaw.modify _ _ _ _ L E N T Arb K A W Wide) as D.
 fold old st in D. rewrite D. reflexivity.
Qed.
End Trace.
End PipelineZicsrWideBank.
