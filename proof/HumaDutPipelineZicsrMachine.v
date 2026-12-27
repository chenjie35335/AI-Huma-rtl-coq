From Huma Require Import HumaDutPipelineZicsrFetch.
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
From Huma Require Import HumaDutPipelineFenceBank HumaDutPipelineWalk HumaDutFenceNextFetch
 HumaDutWalkNextMode HumaDutFrontRetired HumaDutFrontTranslation HumaDutRefinement
 HumaDutWalkTrace HumaDutFetchValid HumaDutPipelineStable.
From Huma Require Import HumaDutLdStep.
From Huma Require Import HumaDutPipelineFenceDecode.
From Huma Require Import HumaDutPipelineZicsrPorts HumaDutPipelineZicsrAddress
 HumaDutPipelineZicsrNext HumaDutPipelineZicsrRead HumaDutPipelineFenceTop
 HumaDutCsrPathField HumaDutCsrPathRequest HumaDutPipelineSeipKnownBus
 HumaDutPipelineSeipSurvivor HumaDutPipelineTrapEvent HumaDutPipelineTrapFault
 HumaDutPipelineIrqAdmits HumaDutIrqExact HumaDutModeNextCause HumaDutFenceNextDenied.
From Huma Require Import HumaDutPipelineZicsrRegisters.
From Huma Require Import HumaDutPipelineZicsrTop HumaDutPipelineZicsrBanks
 HumaDutPipelineZicsrStale HumaDutPipelineZicsrPermit HumaDutCsrPathBundle.
From Huma Require Import HumaDutPipelineZicsrGrant HumaDutCsrNormalImmediate HumaDutCsrNormalReadResult.
From Huma Require Import HumaDutPipelineZicsrRetire HumaDutCsrPathPermit HumaDutCsrPathBank
 HumaDutPipelineFetchReport HumaDutPipelineZicsrSide HumaDutPtwNextLineRecords
 HumaDutCsrPathAccess HumaDutTrapLogic HumaDutCsrPathLookup.
From Huma Require Import HumaDutCsrNormalMisa HumaDutCsrNormalMisaValue HumaDutCsrPathCommit HumaDutCsrNormalPort.
From Huma Require Import HumaDutCsrNormalRequest.
From Huma Require Import HumaDutPipelineZicsrReturn.
Module PipelineZicsrMachine.
Lemma bypass old i:TrapLogic.mode old=3 -> PipelineZicsrFetch.matches old i.
Proof.
 unfold PipelineZicsrFetch.matches,PtwLineRecords.enabled,TrapLogic.mode.
 intro M. rewrite M,andb_false_r. discriminate.
Qed.
Definition addresses:=[0x340;0x140;0x105;0x180;0x342;0x343;0x142;0x143;0x304;0x104;0x303].
Lemma allowed a:In a addresses ->
 In a PipelineSeipKnownBus.addresses /\ (In a PipelineZicsrSide.targets \/ a=0x304 \/ a=0x104) /\
 a<>0x341 /\ a<>0x141 /\ CsrPathLookup.supported a=true /\
 CsrPathAccess.ro a=false /\ CsrPathAccess.debug a=false /\ (3 <? CsrPathAccess.limit a)=false.
Proof.
 assert (Test:forallb (fun v=>existsb (Z.eqb v) PipelineSeipKnownBus.addresses &&
  (existsb (Z.eqb v) PipelineZicsrSide.targets || (v=?0x304) || (v=?0x104)) && negb (v=?0x341) && negb (v=?0x141) &&
  CsrPathLookup.supported v && negb (CsrPathAccess.ro v) && negb (CsrPathAccess.debug v) &&
  negb (3 <? CsrPathAccess.limit v)) addresses=true) by (vm_compute;reflexivity).
 intro I. pose proof (proj1 (forallb_forall _ _) Test a I) as B.
 rewrite !andb_true_iff,!negb_true_iff,!Z.eqb_neq in B.
 destruct B as [[[[[[[J K] R] S] T] U] V] X].
 apply existsb_exists in J as (b&A&E). apply Z.eqb_eq in E. subst b.
 rewrite !orb_true_iff,!Z.eqb_eq in K. destruct K as [[K|K]|K];[|tauto|tauto].
 apply existsb_exists in K as (b&C&E). apply Z.eqb_eq in E. subst b. tauto.
Qed.
Lemma view env s j i a: In a addresses ->
 PipelineZicsrRegisters.view env s j i (PipelineZicsrRegisters.field a).
Proof.
 intros [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]];exact I.
Qed.
Lemma no_pending a: In a addresses -> ((a=?0x344)||(a=?0x144))=false.
Proof. intros [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]];reflexivity. Qed.
Lemma no_misa a: In a addresses -> a<>0x301.
Proof. intros [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]];discriminate. Qed.
Lemma clean old st a: In a addresses -> PipelineZicsrRetire.masks old st a.
Proof. intros [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]];apply PipelineZicsrRetire.inactive;discriminate. Qed.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Definition width:=CsrNormalReadResult.rv32 st \/
 (bitSlice x 7 12=0 /\ CsrNormalImmediate.command x=1).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis M:TrapLogic.mode old=3.
Hypothesis T:LdEnable.trap old=false.
Hypothesis K:CsrPathRequest.candidate x=true.
Hypothesis A:In (bitSlice x 20 32) addresses.
Hypothesis W:CsrPathRequest.write x=true.
Hypothesis R:width.
Lemma covered:PipelineZicsrRetire.operation env s j.
Proof.
 destruct (allowed _ A) as (B&C&D&F&_).
 refine (conj E (conj T (conj K (fun _=>B)))).


Qed.
Lemma permit:PipelineZicsrPermit.access old x.
Proof.
 destruct (allowed _ A) as (_&_&_&_&B&C&D&F).
 unfold PipelineZicsrPermit.access,CsrPathPermit.deny,CsrPathAccess.virtual. cbv zeta.
 rewrite M,B,C,D,F,andb_false_r. reflexivity.
Qed.
Theorem checker:DutTrace.legal init env s (S j) -> StqFastTypeQNoA.rv32im s j ->
 (PhysicalChecker.checked st <-> ~PipelineIrqAdmits.missed old /\ Seip.stable (env j) old).
Proof.
 intros L N. assert (G:PipelineZicsrRegisters.ready env s j i x).
 { intros NZ. split;[unfold width in R;tauto|apply view;exact A]. }
 unfold st. rewrite (PipelineZicsrRetire.known _ _ _ _ L N covered (bypass old i M) G).
 unfold PipelineZicsrRetire.injection,PipelineZicsrRetire.pending,PipelineZicsrPermit.normal,PipelineFetchReport.accepts,PtwLineRecords.enabled.
 assert (H:PipelineZicsrRetire.wide st x=false) by (apply PipelineZicsrRetire.narrow;unfold width in R;tauto).
 unfold TrapLogic.mode in M. fold old st i x. rewrite W,H,(no_pending _ A),M,andb_false_r. unfold PipelineZicsrSide.kept. pose proof (no_misa _ A). pose proof (clean old st _ A). pose proof permit. cbv zeta. tauto.
Qed.
Theorem misa (L:DutTrace.legal init env s (S j)) (N:StqFastTypeQNoA.rv32im s j)
 (Addr:bitSlice x 20 32=0x301)
 (Wide:bitSlice (word old 235483) 30 32<>2)
 (Mask:bitSlice x 7 12<>0 -> Z.land (word old 235483) 0x3c000000=0):
 PipelineZicsrRetire.operation env s j /\
 (PhysicalChecker.checked st <-> ~PipelineIrqAdmits.missed old /\
   CsrNormalPort.result old=word old 235483 /\ Seip.stable (env j) old).
Proof.
 assert (V:CsrNormalReadResult.rv32 st).
 { unfold CsrNormalReadResult.rv32,st. rewrite (proj1 (CsrNormalMisa.edge _ _ _ _ L)). exact Wide. }
 assert (Q:PipelineZicsrRetire.operation env s j).
 { refine (conj E (conj T (conj K (fun _=>_)))).
   - fold i x. rewrite Addr. do 20 right. left. reflexivity.

 }
 assert (G:PipelineZicsrRegisters.ready env s j i x).
 { intros NZ. split;[exact V|]. rewrite Addr.
     exact (Mask NZ). }
 split;[exact Q|]. unfold st. rewrite (PipelineZicsrRetire.known _ _ _ _ L N Q (bypass old i M) G).
 unfold PipelineZicsrRetire.injection,PipelineZicsrRetire.pending,
   PipelineZicsrPermit.normal,PipelineFetchReport.accepts,PtwLineRecords.enabled,PipelineZicsrPermit.access.
 fold old st i x. rewrite W,(PipelineZicsrRetire.narrow st x (fun _=>V)),Addr,M. unfold TrapLogic.mode in M. rewrite M,andb_false_r.
 unfold PipelineZicsrSide.kept. cbv zeta.
 change ((~PipelineIrqAdmits.missed old /\ true=true /\ false=false) /\
    (0x301=0x301 -> word old 323818=word old 235483) /\ PipelineZicsrRetire.masks old st 0x301 /\ Seip.stable (env j) old <-> ~PipelineIrqAdmits.missed old /\ CsrNormalPort.result old=word old 235483 /\ Seip.stable (env j) old).
 assert (Clean:PipelineZicsrRetire.masks old st 0x301) by (apply PipelineZicsrRetire.inactive;discriminate).
 unfold old in *. rewrite (CsrNormalPort.edge _ _ _ _ (DutEdge.previous _ _ _ _ L)). intuition.
Qed.
End Step.
Lemma table a: In a PipelineSeipKnownBus.addresses ->
 CsrPathLookup.supported a=true /\ CsrPathAccess.ro a=(a=?0xf14) /\
 CsrPathAccess.debug a=false /\ (3 <? CsrPathAccess.limit a)=false.
Proof.
 assert (Test:forallb (fun v=>CsrPathLookup.supported v &&
   Bool.eqb (CsrPathAccess.ro v) (v=?0xf14) && negb (CsrPathAccess.debug v) &&
   negb (3 <? CsrPathAccess.limit v)) PipelineSeipKnownBus.addresses=true) by (vm_compute;reflexivity).
 intro I. pose proof (proj1 (forallb_forall _ _) Test a I) as B.
 rewrite !andb_true_iff,!negb_true_iff,Bool.eqb_true_iff in B. tauto.
Qed.
Section Direct.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis M:TrapLogic.mode old=3.
Hypothesis T:LdEnable.trap old=false.
Hypothesis A:In (bitSlice x 20 32) PipelineSeipKnownBus.addresses.
Lemma access:PipelineZicsrPermit.access old x <->
 (CsrPathRequest.write x=true -> bitSlice x 20 32<>0xf14).
Proof.
 destruct (table _ A) as (B&C&D&F).
 unfold PipelineZicsrPermit.access,CsrPathPermit.deny,CsrPathAccess.virtual. cbv zeta.
 rewrite M,B,C,D,F,andb_false_r. destruct (CsrPathRequest.write x).
 - rewrite andb_true_r,orb_false_l,!orb_false_r,Z.eqb_neq. tauto.
 - rewrite andb_false_r. intuition discriminate.
Qed.
Theorem direct: CsrPathRequest.candidate x=true ->
 PipelineZicsrRetire.operation env s j /\
 (PhysicalChecker.checked st <-> ~PipelineIrqAdmits.missed old /\
 (CsrPathRequest.write x=true -> bitSlice x 20 32<>0xf14) /\ PipelineZicsrRetire.injection env s j /\ PipelineZicsrReturn.returned env s j).
Proof.
 intros K. assert (Q:PipelineZicsrRetire.operation env s j).
 { refine (conj E (conj T (conj K (fun _=>A)))).
 }
 split;[exact Q|]. unfold st. rewrite (PipelineZicsrRetire.checker _ _ _ _ L N Q).
 unfold PipelineZicsrRetire.agreement,PipelineZicsrPermit.normal,PipelineFetchReport.accepts,PtwLineRecords.enabled.
 fold old i x. pose proof (bypass old i M) as Bypass. rewrite access. unfold TrapLogic.mode in M. rewrite M,andb_false_r. cbv zeta. tauto.
Qed.
Theorem blind:LoadHistory.opcode x=115 ->
 (LoadHistory.funct3 x=1 \/ LoadHistory.funct3 x=5) -> bitSlice x 7 12=0 ->
 PipelineZicsrRetire.operation env s j /\
 (PhysicalChecker.checked st <-> ~PipelineIrqAdmits.missed old /\
 bitSlice x 20 32<>0xf14 /\ PipelineZicsrRetire.injection env s j).
Proof.
 intros Op Cmd Zero.
 assert (K:CsrPathRequest.candidate x=true) by
  (unfold CsrPathRequest.candidate,LoadHistory.key;destruct Cmd as [F|F];rewrite F,Op;reflexivity).
 assert (W:CsrPathRequest.write x=true) by
  (unfold CsrPathRequest.write,CsrNormalRequest.permits;destruct Cmd as [F|F];rewrite F;reflexivity).
 assert (G:PipelineZicsrReturn.returned env s j) by (intros R;contradiction).
 pose proof (direct K) as Y. rewrite W in Y. tauto.
Qed.
End Direct.
End PipelineZicsrMachine.
