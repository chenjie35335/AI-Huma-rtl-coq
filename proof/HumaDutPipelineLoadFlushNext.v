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
From Huma Require Import HumaDutPipelineZicsrNext HumaDutStqFastTypeStore.
Module PipelineLoadFlushNext.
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
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.
Hypothesis R:RobFlags.kind old i=5.
Let P:=DutEdge.previous _ _ _ _ L.
Lemma head:word old 89879<>0 -> i=O.
Proof.
 intro W. destruct (Frame.at_edge _ _ _ _ P) as [d H].
 pose proof (proj2 (proj2 E)) as V.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as B.
 fold i old in B,V. unfold EdgeRetire.rob_valid in V.
 rewrite (NpcRob.flush_mask d old H W) in V.
 generalize V B. generalize i. intros n Valid Bound.
 do 8 (destruct n;[reflexivity || discriminate Valid|]). lia.
Qed.
Lemma target : word old 89879<>0 -> word old 158389=(prior old i pc pc_in+4) mod 2^32.
Proof.
 intro W. destruct (Frame.at_edge _ _ _ _ P) as [d H].
 pose proof (head W) as I. pose proof R as Ty. rewrite I in Ty.
 assert (M:TrapAgreement.mismatch old=false).
 { unfold TrapAgreement.mismatch,TrapCases.conflict. rewrite Ty.
   destruct (CsrIrq.taken old),(flag old 89879);reflexivity. }
 rewrite (NpcRob.redirect d old H W). pose proof (Redirect.on_trace _ _ _ _ P M) as Z. fold old in Z.
 rewrite Z. unfold Redirect.chosen,ModeEvent.mret,ModeEvent.sret. rewrite T,Ty,!andb_false_r.
 exact (PipelineZicsrNext.advance _ _ _ _ L E N I).
Qed.
Lemma ordinary:SeqFetch.ordinary (Sequential.fetch env s j i).
Proof.
 unfold i. rewrite <- (proj2 (PipelineWidth.instruction _ _ _ _ L N E)).
 assert (D0:LoadHistory.opcode x=x mod 128).
 { unfold LoadHistory.opcode. rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.pow_0_r,Z.div_1_r. reflexivity. }
 unfold SeqFetch.ordinary. fold i x. rewrite D0,(StqFastTypeStore.load_opcode _ K). split;[intros ->;discriminate|].
 split;[intros ->;discriminate|]. repeat split;discriminate.
Qed.
Theorem next : PhysicalEvent.passes st 24.
Proof.
 apply (NpcTrace.property24 _ _ _ _ L). intro _E.
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as Act.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as B.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof T as TT. apply orb_false_iff in TT as [I Z].
 assert (X:word st 208728=0).
 { apply (LdStep.zero d st H 208728 160 14 ltac:(vm_compute;auto)).
   rewrite (LdStep.irq d st H Act),<-(proj1 Arb). exact I. }
 assert (Y:word st 99521=0).
 { apply (LdStep.zero d st H 99521 831 429 ltac:(vm_compute;auto)).
   rewrite <-(proj2 Arb I). exact Z. }
 pose proof (NpcFetch.normal_fetch d st H Act X Y) as G.
 pose proof (SeqFetch.decoded _ _ _ _ L Act X Y) as D.
 unfold SeqFetch.taken in D. rewrite (Sequential.instruction _ _ _ _ _ P B),(SeqFetch.fallthrough _ _ ordinary) in D.
 assert (C:Npc.ctl old i=false).
 { unfold Npc.ctl. change (Npc.ty old i) with (RobFlags.kind old i).
   rewrite R. reflexivity. }
 change (NpcTrace.correspondence old st i). unfold NpcTrace.correspondence. fold st in D.
 rewrite X,Y,G,C,D. destruct (word old 89879=?0) eqn:F.
 - exact (conj eq_refl (PipelineZicsrNext.rvc _ _ _ _ L E N)).
 - apply target. now apply Z.eqb_neq.
Qed.
End Trace.
End PipelineLoadFlushNext.
