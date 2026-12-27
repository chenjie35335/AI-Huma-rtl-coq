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
From Huma Require Import HumaDutPipelineFenceBank HumaDutPipelineFenceRvc HumaDutMatchFtqLogic HumaDutEpcTrace HumaDutRedirect HumaDutNpcRob HumaDutPipelineAdjacent HumaDutContNextGate HumaDutLdStep.
Module PipelineFenceNext.
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst (s (S j)).
Let old:=fst (s j).
Let i:=Slots.slot (env (S j)).
Hypothesis L:DutTrace.legal start env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis K:FenceSlot.barrier (RobFlags.kind old i).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis T:LdEnable.trap old=false.
Hypothesis Arb:CsrIrq.arbitration old st.
Hypothesis Op:GprOriginMatch.insn (GprOrigin.source s j i) mod 128=15.
Let P:=DutEdge.previous _ _ _ _ L.
Lemma rvc : word old (Npc.rvc i)=0.
Proof.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as B.
 assert (R:ContGate.rst old=true).
 { destruct (ContGate.context _ _ _ _ P) as [d [_ [_ X]]]. fold old in X.
   destruct (ContGate.rst old);[reflexivity|]. discriminate (Retire.unique _ _ _ _ _ (proj1 (proj2 E)) X). }
 destruct (PipelineAdjacent.issued _ _ _ _ P N i B R (proj2 (proj2 E))) as [k Z].
 exact (PclenShared.fixed _ _ _ _ _ _ P B Z).
Qed.
Lemma target : word old 89879<>0 -> word old 158389=(prior old i pc pc_in+4) mod 2^32.
Proof.
 intro F. destruct (Stq.on_trace _ _ _ _ P) as [d [H U]].
 pose proof (PipelineFenceBank.head _ _ _ _ L E K) as K0. fold old in K0.
 pose proof (FenceSlot.at_head _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L)) E K) as I. fold i in I.
 assert (M:TrapAgreement.mismatch old=false).
 { unfold TrapAgreement.mismatch,TrapCases.conflict. destruct K0 as [->|[->| ->]];
   destruct (flag old 89879),(CsrIrq.taken old);reflexivity. }
 rewrite (NpcRob.redirect d old H F). pose proof (Redirect.on_trace _ _ _ _ P M) as R. fold old in R.
 rewrite R. unfold Redirect.chosen. rewrite T.
 assert (Y:ModeEvent.mret old=false /\ ModeEvent.sret old=false).
 { unfold ModeEvent.mret,ModeEvent.sret. destruct K0 as [->|[->| ->]];destruct (flag old 89879);split;reflexivity. }
 rewrite (proj1 Y),(proj2 Y),I.
 pose proof (Npc.add_ok d old H 158385 268 61 130106 158384 _ _ ltac:(vm_compute;reflexivity)
  (PhysicalPc.get _ _ H 130106 32 267 631 ltac:(vm_compute;auto))
  (PhysicalPc.get _ _ H 158384 32 266 49 ltac:(vm_compute;auto))) as A.
 pose proof (LoadLogic.mux d old H 158384 266 49 32 130157 (RV.lit 32 2) (RV.lit 32 4) _ 2 4
  ltac:(vm_compute;reflexivity) ltac:(lia) (LoadLogic.tap_bit d old H 130157 251 86 ltac:(vm_compute;auto))
  ltac:(split;[lia|reflexivity]) ltac:(split;[lia|reflexivity])) as G.
 pose proof (MatchFtqBus.same _ _ _ _ _ G) as V. unfold flag in V.
 pose proof rvc as C. rewrite I in C. rewrite (PipelineFenceRvc.same d old H U),C in V.
 change (word old 158384=4) in V. destruct (EpcTrace.paired _ _ _ _ P) as [X Z]. fold old in X,Z.
 change (word old 158385=(word old 130260+4) mod 2^32).
 rewrite (MatchFtqBus.same d old 158385 32 ((word old 130106+word old 158384) mod 2^32) A),V,X,Z. reflexivity.
Qed.

Lemma opcode : Sequential.fetch env s j i mod 128=15.
Proof. unfold i. rewrite <-(proj2 (PipelineWidth.instruction _ _ _ _ L N E)). exact Op. Qed.
Lemma ordinary: SeqFetch.ordinary (Sequential.fetch env s j i).
Proof.
 set (x:=Sequential.fetch env s j i). assert (D:LoadHistory.opcode x=x mod 128).
 { unfold LoadHistory.opcode. rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.pow_0_r,Z.div_1_r. reflexivity. }
 unfold SeqFetch.ordinary. assert (Q:x mod 128=15) by exact opcode. rewrite D,Q. split;[intros ->;discriminate|].
 split;[intros ->;discriminate|]. repeat split;discriminate.
Qed.
Theorem next : PhysicalEvent.passes st 24.
Proof.
 apply (NpcTrace.property24 _ _ _ _ L). intro _E.
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as A.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as B.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof T as TT. apply orb_false_iff in TT as [I Z].
 assert (X:word st 208728=0).
 { apply (LdStep.zero d st H 208728 160 14 ltac:(vm_compute;auto)).
   rewrite (LdStep.irq d st H A),<-(proj1 Arb). exact I. }
 assert (Y:word st 99521=0).
 { apply (LdStep.zero d st H 99521 831 429 ltac:(vm_compute;auto)).
   rewrite <-(proj2 Arb I). exact Z. }
 pose proof (NpcFetch.normal_fetch d st H A X Y) as G.
 pose proof (SeqFetch.decoded _ _ _ _ L A X Y) as D.
 unfold SeqFetch.taken in D. rewrite (Sequential.instruction _ _ _ _ _ P B),(SeqFetch.fallthrough _ _ ordinary) in D.
 assert (C:Npc.ctl old i=false).
 { unfold Npc.ctl. change (Npc.ty old i) with (RobFlags.kind old i).
   destruct K as [->|[->| ->]];reflexivity. }
 change (NpcTrace.correspondence old st i). unfold NpcTrace.correspondence. fold st in D.
 rewrite X,Y,G,C,D. destruct (word old 89879=?0) eqn:F.
 - exact (conj eq_refl rvc).
 - apply target. now apply Z.eqb_neq.
Qed.
Theorem event : PhysicalEvent.passes st 25.
Proof. exact (PhysicalEvent.trace _ _ _ _ L (fun _=>CsrIrq.event _ _ _ _ L Arb) 25%nat ltac:(lia)). Qed.
End Trace.
End PipelineFenceNext.
