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
From Huma Require Import HumaDutPipelineZicsrRead HumaDutPipelineZicsrValue
 HumaDutBankPins HumaDutBankDut HumaDutCsrPrecise HumaDutCsrWrite HumaDutCsrExact.
From Huma Require HumaEmbed.
Module PipelineZicsrBankRead.
Import CsrRoute PhysicalEvent.
Definition unchanged old st :=
 CsrWrite.hold old /\
 forall n c, BankRead.checked n -> BankPins.lookup n=Some c ->
 PhysicalCsr.registered n=Some (BankPins.cs c) ->
 CsrReadonly.write old (BankPins.addr c)=true ->
 BankPins.dut_value old c=word st (pre (BankPins.cs c)).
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
Hypothesis W:CsrPathRequest.write x=false.
Let Active:=StoreRetirement.active _ _ _ _ L E.
Lemma terminal:terminal st i=true.
Proof. exact (proj2 (CsrPathExact.terminal_iff _ _ _ _ L E)
  (proj2 (proj2 (PipelineZicsrRead.single _ _ _ _ L E N T K A)))). Qed.
Lemma quiet:CsrCommands.quiet st.
Proof.
 refine (BankRead.quiet_fetch _ _ _ _ L Active _ (PipelineZicsrValue.accepted _ _ _ _ L E T Arb)).
 intro Acc. unfold lane.
 rewrite (FetchLine.previous _ _ _ _ _ L (proj1 (Slots.on_trace _ _ _ _ L))),
     (Sequential.instruction _ _ _ _ _ (DutEdge.previous _ _ _ _ L) (proj1 (Slots.on_trace _ _ _ _ L))).
 rewrite <- (PipelineZicsrRead.source _ _ _ _ L E N). exact (PipelineSeipOff.nonwrite _ W).
Qed.
Lemma port n c: BankRead.checked n -> BankPins.lookup n=Some c ->
 PhysicalCsr.registered n=Some (BankPins.cs c) ->
 (passes st n <-> (CsrReadonly.write old (BankPins.addr c)=true ->
 BankPins.dut_value old c=word st (pre (BankPins.cs c)))).
Proof.
 intros B F R.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (DutEdge.at_edge _ _ _ _ L) as [p [P V]].
 destruct (Slots.on_trace _ _ _ _ L) as [I S0].
 pose proof (PhysicalCsr.validated _ _ R) as J.
 pose proof (CsrPrecise.exact_value d st H n (BankPins.cs c) i Active
    ltac:(unfold BankRead.checked in B;lia) J I (S0 _ (proj1 J))) as X.
 destruct J as (_ & _ & _ & _ & _ & r & m & Z0).
 destruct (BankPins.references _ _ F d st H Active) as [_ Ref].
 change (Frame.rd d st (spec (BankPins.cs c))=NativeStore.value 32 (BankPins.spec_value st c)) in Ref.
 rewrite (proj1 (typed d st H _ _ _ _ Z0)) in Ref.
 assert (Val:word st (spec (BankPins.cs c))=word st (pre (BankPins.cs c))).
 { unfold word at 1. rewrite Ref.
   change (BankPins.spec_value st c=word st (pre (BankPins.cs c))).
   unfold BankPins.spec_value. rewrite (BankRead.off st _ (fun _=>quiet)). reflexivity. }
 rewrite X,Val. unfold sampled. rewrite terminal,(BankDut.captured _ _ F p old st P V).
 destruct (CsrReadonly.write old (BankPins.addr c));[split;[auto|intro Eq;exact (Eq eq_refl)]|split;[intros _ Z;discriminate Z|reflexivity]].
Qed.
Theorem all : (forall n,BankRead.checked n -> passes st n) <-> unchanged old st.
Proof.
 pose proof (CsrPrecise.readonly _ _ _ _ L Active) as Pair.
 split.
 - intro D. split.
   + exact (proj1 Pair (conj (D 28%nat ltac:(unfold BankRead.checked;lia))
                              (D 32%nat ltac:(unfold BankRead.checked;lia))) terminal).
   + intros n c B F R. exact (proj1 (port n c B F R) (D n B)).
 - intros [Hold Other] n B.
   destruct (BankRead.classify n B) as [Y|[->|[->|[[a U]|[c [F R]]]]]].
   + exact (HumaEmbed.identity_ports _ _ _ _ _ L Y).
   + exact (proj1 (proj2 Pair (fun _=>Hold))).
   + exact (proj2 (proj2 Pair (fun _=>Hold))).
   + exact (proj2 (CsrExact.exact_bank _ _ _ _ L Active) (CsrExact.clear _ quiet) n a U).
   + exact (proj2 (port n c B F R) (Other n c B F R)).
Qed.
End Trace.
End PipelineZicsrBankRead.
