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
From Huma Require Import HumaDutPipelineFenceNext HumaDutFenceNextFetch.
From Huma Require Import HumaDutRobDone HumaDutRobDoneSpan HumaDutNpcRob HumaDutStqFastTypeQNoA
 HumaDutPipelineWidth HumaDutStqFastTypeStore HumaDutCsrPathDenied HumaDutSeip HumaDutPipelinePassiveBank.
From Huma Require Import HumaDutPipelineLoadFlushBank HumaDutPipelineFlushCause HumaDutPipelineFlushOwner.
Module PipelineWfi.
Import Sequential.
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
Hypothesis K:x=0x10500073.
Hypothesis Kind:RobFlags.kind old i=11.
Let P:=DutEdge.previous _ _ _ _ L.
Lemma F:word old 89879=0.
Proof.
 destruct (Z.eq_dec (word old 89879) 0) as [Z|W];[exact Z|].
 destruct (proj1 (orb_false_iff _ _) T) as [Y Z].
 destruct (PipelineFlushCause.event _ _ _ _ _ L E Y Z W) as [_ U].
 unfold PipelineFlushCause.serial in U. fold old i in U. rewrite Kind in U.
 assert (B:RobFlags.on old i 5=true) by (intuition discriminate).
 destruct (PipelineFlushOwner.event _ _ _ _ _ L E N (proj1 (Slots.on_trace _ _ _ _ L)) B) as [R|R];fold old i in R;congruence.
Qed.
Lemma F0:flag old 89879=false.
Proof. unfold flag. rewrite F. reflexivity. Qed.
Lemma fetched:Sequential.fetch env s j i=0x10500073.
Proof. unfold i. rewrite <-(proj2 (PipelineWidth.instruction _ _ _ _ L N E)). exact K. Qed.
Lemma ordinary : SeqFetch.ordinary (Sequential.fetch env s j i).
Proof. rewrite fetched. unfold SeqFetch.ordinary. repeat split;discriminate. Qed.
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
   rewrite Kind. reflexivity. }
 change (NpcTrace.correspondence old st i). unfold NpcTrace.correspondence. fold st in D.
 rewrite X,Y,G,C,D. rewrite F. exact (conj eq_refl (PipelineFenceNext.rvc _ _ _ _ L E N)).
Qed.
Lemma off:Grant.access old=false.
Proof. unfold Grant.access. rewrite F0,andb_false_r. reflexivity. Qed.
Lemma quiet:PipelineSeipPassive.quiet env s j i.
Proof. split;[intro;left;exact off|intro]. rewrite fetched. unfold CsrRead.nonwrite,CsrRead.modifies_only. change (LoadHistory.key 0x10500073) with 115. cbn [In]. intuition discriminate. Qed.
Lemma disabled:flag old 57254=false.
Proof.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 exact (Grant.disabled _ _ H off).
Qed.
Theorem privilege : PhysicalEvent.passes st 27.
Proof.
 pose proof (StoreRetirement.active _ _ _ _ L E) as A.
 pose proof Arb as D.
 pose proof (DutEdge.previous _ _ _ _ L) as Prev.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as B.
 assert (Nm:TrapAgreement.mismatch old=false).
 { unfold TrapAgreement.mismatch,TrapCases.conflict. now rewrite F0,andb_false_r. }
 destruct (proj1 (orb_false_iff _ _) T) as [I J].
 assert (Y:FetchLine.instruction old i=0x10500073).
 { unfold old,i. rewrite (instruction _ _ _ _ _ P B). exact fetched. }
 destruct (Frame.at_edge _ _ _ _ P) as [d O].
 pose proof (ModeNextFlush.flush _ _ O i (proj2 (proj2 E))) as G. fold old in G.
 assert (X:ModeNext.returns old i).
 { unfold ModeNext.returns. rewrite Y. split;split;intro U.
   - pose proof F0. pose proof (G (or_introl U)). congruence.
   - discriminate.
   - pose proof F0. pose proof (G (or_intror U)). congruence.
   - discriminate. }
 pose proof (proj2 (ModeNext.normal _ _ _ _ L A D I J) X) as R.
 pose proof (ModeStep.transition27 _ _ _ _ L A D Nm (ModePolicy.reduce _ _ _ _ i L R)) as U.
 exact (CsrRoute.on_trace _ _ _ _ _ _ L pin27 ltac:(lia) (PhysicalCsr.transfer _ _ _ U)).
Qed.

Theorem status : PhysicalEvent.passes st 33.
Proof.
 pose proof (StoreRetirement.active _ _ _ _ L E) as A.

 destruct (Frame.at_edge _ _ _ _ L) as [d H0].
 pose proof (proj1 (CsrPathDenied.normal _ _ H0 old A Arb T)) as Acc.
 pose proof (PipelineSeipPassive.passive _ _ _ _ L quiet) as passive.
 pose proof (BankRead.quiet_fetch _ _ _ _ L A passive Acc) as Q.
 pose proof (LoadFetch.fetch _ _ _ _ L A) as X.
 fold st i in Q,X,Acc. rewrite Acc in X.
 assert (Y:word st 209152=0x10500073).
 { rewrite X. unfold st,i. pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
   rewrite (FetchLine.previous _ _ _ _ _ L I),(instruction _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I).
   exact fetched. }
 assert (Mm:(0x30200073 =? word st 209152)=false) by (rewrite Y;reflexivity).
 assert (S0:(0x10200073 =? word st 209152)=false) by (rewrite Y;reflexivity).
 refine (CsrRoute.on_trace _ _ _ _ _ _ L pin33 ltac:(lia) (PhysicalCsr.transfer _ _ _
   (CsrNormalFinal.status _ _ _ _ L A Arb T _))).
 change (CsrNormalFinal.check33 old st i).
 unfold CsrNormalFinal.check33,CsrNormalFinal.sensitive,CsrNormalFinal.hit,CsrNormalFinal.ret,
   CsrNormalInject.writes,CsrReadonly.write,ModeEvent.mret,ModeEvent.sret,BankRef.asserted.
 destruct Q as (U & V & W0 & TT & H & G).
 rewrite U,V,W0,TT,H,G,Mm,S0,disabled.
 rewrite F0.
 destruct (CsrRoute.terminal st i),(flag st 209125);discriminate.
Qed.
Theorem bank n : (26<=n<=61)%nat ->
 (PhysicalEvent.passes st n <-> (n=37%nat \/ n=51%nat -> CsrPathExact.required env s j i)).
Proof. exact (PipelineLoadFlushBank.groups _ _ _ _ L E N T Arb quiet privilege status n). Qed.
Theorem all :
 ((forall n,(26<=n<=61)%nat -> PhysicalEvent.passes st n) <-> CsrPathExact.required env s j i).
Proof.
 split.
 - intro A. exact (proj1 (bank 37%nat ltac:(lia)) (A 37%nat ltac:(lia)) (or_introl eq_refl)).
 - intros Req n B. exact (proj2 (bank n B) (fun _=>Req)).
Qed.
End Trace.
End PipelineWfi.
