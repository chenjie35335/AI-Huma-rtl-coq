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
From Huma Require Import HumaDutPipelineFenceBank HumaDutPipelinePassiveBank
 HumaDutFenceNextFetch HumaDutCsrPathDenied.
From Huma Require Import HumaDutPipelineReturnHead HumaDutModeNextLegal HumaDutLdStep
 HumaDutCsrPrecise HumaDutCsrNormalStatus HumaDutCsrNormalDut HumaDutCsrNormalStep
 HumaDutStatusBits HumaDutStatusRef HumaDutTrapNextReplay HumaDutTrapLogic HumaDutModeDut.
Import StatusBits PhysicalEvent CsrRoute.
Local Open Scope Z_scope.
From Huma Require Import HumaDutPipelineReturnBits HumaDutPipelineReturnStatus HumaDutCsrNormalStep.
Module PipelineReturnBank.
Import Sequential PipelineReturnBits.
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst(s(S j)).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal start env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis T:LdEnable.trap old=false.
Hypothesis Arb:CsrIrq.arbitration old st.
Hypothesis K:x=0x30200073 \/ x=0x10200073.
Let m:=x=?0x30200073.
Hypothesis R:RobFlags.kind old i=(if m then 14 else 15).
Let Active:=StoreRetirement.active _ _ _ _ L E.
Lemma single:i=O /\ flag old 89879=true /\ RobSpan.count old=S i.
Proof.
 assert (H:RobFlags.kind old i=14 \/ RobFlags.kind old i=15) by (rewrite R;destruct m;auto).
 destruct (PipelineReturnHead.event _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L)) E H) as (U&V&J).
 rewrite U. auto.
Qed.
Lemma head:RobFlags.kind old O=(if m then 14 else 15).
Proof. rewrite <-(proj1 single). exact R. Qed.
Lemma pin:CsrPathExact.required env s j i <-> Seip.stable (env j) old.
Proof.
 unfold old. rewrite (CsrPathExact.previous_iff _ _ _ _ L E).
 unfold CsrPathExact.required. split;[intro H;exact (H (proj2 (proj2 single)))|auto].
Qed.
Lemma code:fetch env s j i=ModeNextLegal.encoding m.
Proof.
 unfold i. rewrite <-(proj2 (PipelineWidth.instruction _ _ _ _ L N E)).
 change (x=ModeNextLegal.encoding m). unfold m. destruct K as [->| ->];reflexivity.
Qed.
Lemma quiet:PipelineSeipPassive.quiet env s j i.
Proof.
 split.
 - intros _. left. unfold Grant.access. fold old. rewrite head. destruct m;reflexivity.
 - intros _. fold i. rewrite code. destruct m;vm_compute;intuition discriminate.
Qed.
Theorem privilege:passes st 27.
Proof.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 pose proof (PipelineReturnStatus.clear d old H T) as D.
 destruct (proj1 (orb_false_iff _ _) T) as [I J].
 assert (X:ModeNext.returns old i).
 { unfold ModeNext.returns. unfold old,i.
   rewrite (instruction _ _ _ _ _ (DutEdge.previous _ _ _ _ L) (proj1 (Slots.on_trace _ _ _ _ L))).
   fold old i. rewrite code,head. destruct m;cbn;intuition discriminate. }
 pose proof (proj2 (ModeNext.normal _ _ _ _ L Active Arb I J) X) as Y.
 pose proof (ModeStep.transition27 _ _ _ _ L Active Arb D (ModePolicy.reduce _ _ _ _ i L Y)) as U.
 exact (CsrRoute.on_trace _ _ _ _ _ _ L pin27 ltac:(lia) (PhysicalCsr.transfer _ _ _ U)).
Qed.
Theorem status:passes st 33 <-> agrees m (word old 235490).
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (Slots.on_trace _ _ _ _ L) as [Bound Route].
 rewrite (CsrPrecise.exact_value d st H 33 bank33 i Active ltac:(lia) pin33 Bound (Route _ (proj1 pin33))).
 destruct (CsrNormal.selectors d st old H Active Arb T) as [NoI NoT].
 pose proof (proj1 (CsrPathDenied.normal d st H old Active Arb T)) as Acc.
 pose proof (LoadFetch.fetch _ _ _ _ L Active) as F. fold st i in F. rewrite Acc in F.
 assert (X:word st 209152=ModeNextLegal.encoding m).
 { rewrite F. unfold st,i. rewrite (FetchLine.previous _ _ _ _ _ L Bound),
    (instruction _ _ _ _ _ (DutEdge.previous _ _ _ _ L) Bound). exact code. }
 pose proof (PipelineReturnStatus.result d st m H Active NoI NoT Acc X) as Y.
 destruct (DutEdge.at_edge _ _ _ _ L) as [p [P V]].
 destruct (CsrNormalFinal.captured p old P st V T) as [Prev Next].
 assert (U:terminal st i=true) by exact (proj2 (CsrPathExact.terminal_iff _ _ _ _ L E) (proj2 (proj2 single))).
 unfold sampled. rewrite U.
 change (word st 232791=word st 100484 <-> agrees m (word old 235490)).
 rewrite Y,Prev,Next,(PipelineReturnStatus.update p old m P T (proj1 (proj2 single)) head).
 exact (PipelineReturnBits.exact _ _).
Qed.
Theorem all : (forall n,(26<=n<=61)%nat -> passes st n) <->
 agrees m (word old 235490) /\ Seip.stable (env j) old.
Proof.
 split.
 - intro P. split;[exact (proj1 status (P 33%nat ltac:(lia)))|].
   apply (proj1 pin). exact (proj1 (proj1 (PipelineSeipPassive.masks _ _ _ _ L E quiet)) (P 37%nat ltac:(lia))).
 - intros [S0 F] n B.
   assert (G:n=26%nat \/ n=27%nat \/ PipelineSeipPassive.scope n \/ n=33%nat \/ n=49%nat \/ In n [39;40;41;45;47;48]%nat)
     by (unfold PipelineSeipPassive.scope,BankRead.checked;cbn;lia).
   destruct G as [->|[->|[G|[->|[->|J]]]]].
   + exact (PhysicalEvent.trace _ _ _ _ L (fun _=>CsrIrq.event _ _ _ _ L Arb) 26%nat ltac:(lia)).
   + exact privilege.
   + exact (proj2 (PipelineSeipPassive.bank _ _ _ _ L E quiet n G) (fun _=>proj2 pin F)).
   + exact (proj2 status S0).
   + exact (proj1 (CsrAlias.aliases _ _ _ _ 33%nat 49%nat L (or_introl eq_refl)) (proj2 status S0)).
   + pose proof (PipelinePassiveBank.extra _ _ _ _ L E T Arb (proj1 (PipelineWidth.instruction _ _ _ _ L N E)) quiet) as Ex.
     destruct J as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
     * exact (Ex 39%nat _ _ eq_refl eq_refl pin39 ltac:(lia)).
     * exact (Ex 40%nat _ _ eq_refl eq_refl pin40 ltac:(lia)).
     * exact (Ex 41%nat _ _ eq_refl eq_refl pin41 ltac:(lia)).
     * exact (Ex 45%nat _ _ eq_refl eq_refl pin45 ltac:(lia)).
     * exact (Ex 47%nat _ _ eq_refl eq_refl pin47 ltac:(lia)).
     * exact (Ex 48%nat _ _ eq_refl eq_refl pin48 ltac:(lia)).
Qed.
End Trace.
End PipelineReturnBank.
