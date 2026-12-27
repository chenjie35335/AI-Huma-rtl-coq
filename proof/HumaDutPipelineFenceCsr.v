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
Module PipelineFenceCsr.
Import Sequential.
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst (s (S j)).
Let old:=fst (s j).
Let i:=Slots.slot (env (S j)).
Hypothesis L:DutTrace.legal start env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis T:LdEnable.trap old=false.
Hypothesis Arb:CsrIrq.arbitration old st.
Hypothesis Acc:LoadDecode.accepted st=true.
Hypothesis M:PhysicalChecker.matching old st i.
Hypothesis Op:fetch env s j i mod 128=15.
Hypothesis K:FenceSlot.barrier (RobFlags.kind old O).
Lemma off:Grant.access old=false.
Proof. unfold Grant.access. destruct K as [->|[->| ->]];reflexivity. Qed.
Lemma quiet:PipelineSeipPassive.quiet env s j i.
Proof. split;[intro;left;exact off|intro;apply NormalBank.skip;lia]. Qed.
Lemma passive:BankRead.passive st i.
Proof. exact (PipelineSeipPassive.passive _ _ _ _ L quiet). Qed.
Lemma no_csr : ~ (Transactions.possible st i \/ Transactions.drives_csr old st i=true).
Proof.
 intros [[A B]|W];[exact (B (passive A))|].
 unfold Transactions.drives_csr in W. rewrite off,andb_false_r in W. discriminate.
Qed.
Lemma disabled : flag old 57254=false.
Proof.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 exact (Grant.disabled _ _ H off).
Qed.
Lemma extra n f c : PhysicalCsr.registered n=Some f -> CsrNormalPins.lookup n=Some c ->
 CsrRoute.wiring n f -> (17<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof.
 intros R B W N.
 refine (CsrRoute.on_trace _ _ _ _ _ _ L W N (PhysicalCsr.transfer _ _ _
   (CsrNormalMisaLink.reduce _ _ _ _ L (StoreRetirement.active _ _ _ _ L E) Arb (fun _=>M) n f R _))).
 unfold CsrNormalMisaLink.requirement. fold old st i. rewrite B.
 rewrite T.
 intro J. contradiction (no_csr J).
Qed.
Theorem privilege : PhysicalEvent.passes st 27.
Proof.
 pose proof (StoreRetirement.active _ _ _ _ L E) as A.
 pose proof Arb as D.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as B.
 assert (N:TrapAgreement.mismatch old=false).
 { unfold TrapAgreement.mismatch,TrapCases.conflict. destruct K as [->|[->| ->]];destruct (flag old 89879),(CsrIrq.taken old);reflexivity. }
 apply orb_false_iff in T as [I J].
 assert (Y:FetchLine.instruction old i mod 128<>115).
 { unfold old,i. rewrite (instruction _ _ _ _ _ P B). fold i. lia. }
 assert (X:ModeNext.returns old i).
 { unfold ModeNext.returns. unfold FenceSlot.barrier in K. split;split;intro U.
   - lia.
   - rewrite U in Y. contradiction (Y eq_refl).
   - lia.
   - rewrite U in Y. contradiction (Y eq_refl). }
 pose proof (proj2 (ModeNext.normal _ _ _ _ L A D I J) X) as R.
 pose proof (ModeStep.transition27 _ _ _ _ L A D N (ModePolicy.reduce _ _ _ _ i L R)) as U.
 exact (CsrRoute.on_trace _ _ _ _ _ _ L pin27 ltac:(lia) (PhysicalCsr.transfer _ _ _ U)).
Qed.

Theorem status : PhysicalEvent.passes st 33.
Proof.
 pose proof (StoreRetirement.active _ _ _ _ L E) as A.

 pose proof (BankRead.quiet_fetch _ _ _ _ L A passive Acc) as Q.
 pose proof (LoadFetch.fetch _ _ _ _ L A) as X.
 fold st i in Q,X,Acc. rewrite Acc in X.
 assert (Y:word st 209152 mod 128<>115).
 { rewrite X. unfold st,i. pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
   rewrite (FetchLine.previous _ _ _ _ _ L I),(instruction _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I).
   fold i. lia. }
 assert (Mm:(0x30200073 =? word st 209152)=false) by (apply Z.eqb_neq;intro Z;rewrite <- Z in Y;contradiction (Y eq_refl)).
 assert (S0:(0x10200073 =? word st 209152)=false) by (apply Z.eqb_neq;intro Z;rewrite <- Z in Y;contradiction (Y eq_refl)).
 refine (CsrRoute.on_trace _ _ _ _ _ _ L pin33 ltac:(lia) (PhysicalCsr.transfer _ _ _
   (CsrNormalFinal.status _ _ _ _ L A Arb T _))).
 change (CsrNormalFinal.check33 old st i).
 unfold CsrNormalFinal.check33,CsrNormalFinal.sensitive,CsrNormalFinal.hit,CsrNormalFinal.ret,
   CsrNormalInject.writes,CsrReadonly.write,ModeEvent.mret,ModeEvent.sret,BankRef.asserted.
 destruct Q as (U & V & W & TT & H & G).
 rewrite U,V,W,TT,H,G,Mm,S0,disabled.
 destruct K as [->|[->| ->]];destruct (flag old 89879);
 destruct (CsrRoute.terminal st i),(flag st 209125);discriminate.
Qed.
Theorem bank n : (26<=n<=61)%nat ->
 (PhysicalEvent.passes st n <-> (n=37%nat \/ n=51%nat -> CsrPathExact.required env s j i)).
Proof.
 intro R.
 destruct (Nat.eq_dec n 37) as [->|X].
 { exact (PipelineSeipPassive.bank _ _ _ _ L E quiet 37%nat ltac:(unfold PipelineSeipPassive.scope;auto)). }
 destruct (Nat.eq_dec n 51) as [->|Y].
 { exact (PipelineSeipPassive.bank _ _ _ _ L E quiet 51%nat ltac:(unfold PipelineSeipPassive.scope;auto)). }
 split;[intros _ Z;lia|intro].
 assert (G:n=26%nat \/ n=27%nat \/ PipelineSeipPassive.scope n \/ n=33%nat \/ n=49%nat \/ In n [39;40;41;45;47;48]%nat)
   by (unfold PipelineSeipPassive.scope,BankRead.checked;cbn;lia).
 destruct G as [->|[->|[B|[->|[->|J]]]]].
 - exact (PhysicalEvent.trace _ _ _ _ L (fun _=>CsrIrq.event _ _ _ _ L Arb) 26%nat ltac:(lia)).
 - exact privilege.
 - exact (proj2 (PipelineSeipPassive.bank _ _ _ _ L E quiet n B) ltac:(intros;lia)).
 - exact status.
 - exact (proj1 (CsrAlias.aliases _ _ _ _ 33%nat 49%nat L (or_introl eq_refl)) status).
 - destruct J as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
   + exact (extra 39%nat _ _ eq_refl eq_refl pin39 ltac:(lia)).
   + exact (extra 40%nat _ _ eq_refl eq_refl pin40 ltac:(lia)).
   + exact (extra 41%nat _ _ eq_refl eq_refl pin41 ltac:(lia)).
   + exact (extra 45%nat _ _ eq_refl eq_refl pin45 ltac:(lia)).
   + exact (extra 47%nat _ _ eq_refl eq_refl pin47 ltac:(lia)).
   + exact (extra 48%nat _ _ eq_refl eq_refl pin48 ltac:(lia)).
Qed.
End Trace.
End PipelineFenceCsr.
