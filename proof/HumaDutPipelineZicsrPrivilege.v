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
From Huma Require Import HumaDutPipelineZicsrMachine.
Module PipelineZicsrPrivilege.
Definition allowed old a w:=
 (TrapLogic.mode old=3 /\ (w=true -> a<>0xf14)) \/
 (TrapLogic.mode old=1 /\ a<0x200 /\ (a=0x180 -> Z.testbit (word old 235490) 20=false)).
Lemma limits a:In a PipelineSeipKnownBus.addresses ->
 CsrPathAccess.limit a=(if a<?0x200 then 1 else 3).
Proof.
 assert (Y:forallb (fun v=>CsrPathAccess.limit v =? (if v<?0x200 then 1 else 3))
   PipelineSeipKnownBus.addresses=true) by (vm_compute;reflexivity).
 intro A. exact (proj1 (Z.eqb_eq _ _) (proj1 (forallb_forall _ _) Y a A)).
Qed.
Lemma access old x:In (bitSlice x 20 32) PipelineSeipKnownBus.addresses ->
 (TrapLogic.mode old=0 \/ TrapLogic.mode old=1 \/ TrapLogic.mode old=3) ->
 (PipelineZicsrPermit.access old x <-> allowed old (bitSlice x 20 32) (CsrPathRequest.write x)).
Proof.
 intros A M. destruct (PipelineZicsrMachine.table _ A) as (B&C&D&F).
 unfold PipelineZicsrPermit.access,CsrPathPermit.deny,CsrPathAccess.virtual,allowed. cbv zeta.
 rewrite B,C,D,(limits _ A),!orb_false_iff,!andb_false_iff,!Z.eqb_neq.
 rewrite !Z.ltb_ge.
 assert (Imp:forall b:bool, forall Y:Prop, Y \/ b=false <-> (b=true -> Y)).
 { intros [] Y;intuition discriminate. }
 rewrite Imp. change (negb true=false) with (false=false).
 destruct M as [M|[M|M]];rewrite M;destruct (Z.ltb_spec (bitSlice x 20 32) 0x200);intuition (try congruence;try lia).
 destruct (Z.eq_dec (bitSlice x 20 32) 384);tauto.
Qed.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let a:=bitSlice x 20 32.
Let w:=CsrPathRequest.write x.
Let grant:=allowed old a w.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis T:LdEnable.trap old=false.
Hypothesis K:CsrPathRequest.candidate x=true.
Hypothesis A:In a PipelineSeipKnownBus.addresses.
Hypothesis M:TrapLogic.mode old=0 \/ TrapLogic.mode old=1 \/ TrapLogic.mode old=3.
Theorem selected:
 PipelineZicsrRetire.operation env s j /\
 (PhysicalChecker.checked st <-> grant /\ ~PipelineIrqAdmits.missed old /\
 PipelineFetchReport.accepts old i=true /\ PipelineZicsrRetire.injection env s j /\ PipelineZicsrReturn.returned env s j /\ PipelineZicsrFetch.matches old i).
Proof.

 assert (P:PipelineZicsrPermit.access old x <-> grant) by exact (access _ _ A M).
 assert (Q:PipelineZicsrRetire.operation env s j).
 { exact (conj E (conj T (conj K (fun _=>A)))). }
 split;[exact Q|]. unfold st. rewrite (PipelineZicsrRetire.checker _ _ _ _ L N Q).
 unfold PipelineZicsrRetire.agreement,PipelineZicsrPermit.normal. fold old i x. rewrite P. tauto.
Qed.
Theorem user: TrapLogic.mode old=0 ->
 PipelineZicsrRetire.operation env s j /\ ~PhysicalChecker.checked st.
Proof.
 intro U. refine (PipelineZicsrRetire.denied _ _ _ _ L N E T K _).
 intros (_&_&R). destruct (proj1 (access old x A (or_introl U)) R) as [[X _]|[X _]];congruence.
Qed.
End Trace.
End PipelineZicsrPrivilege.
