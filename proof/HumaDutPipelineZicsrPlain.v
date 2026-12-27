From Huma Require Import HumaDutPipelineZicsrFetch.
From Huma Require Import HumaDutPipelineZicsrSide.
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
From Huma Require Import HumaDutPipelineZicsrPending.
From Huma Require Import HumaDutCsrPathPermit HumaDutCsrPathAccess.
From Huma Require Import HumaDutPipelineZicsrEnable.
From Huma Require Import HumaDutPipelineZicsrEpc HumaDutPipelineZicsrDelegate HumaDutPipelineZicsrVector HumaDutCsrNormalPins.
From Huma Require Import HumaDutPipelineStatusDelta HumaDutPipelineStatusWrite.
From Huma Require Import HumaDutPipelineZicsrReturn.
From Huma Require Import HumaDutPipelineZicsrReadOnly.
From Huma Require Import HumaDutPipelineZicsrWideTrap HumaDutPipelineZicsrWideBank HumaDutPipelineWideMasks.
From Huma Require Import HumaDutPipelineZicsrRetire HumaDutPipelineZicsrReadState HumaDutPipelineZicsrBankPrior
 HumaDutPipelineZicsrReadPending HumaDutPipelineZicsrReadTrap HumaDutPipelineStaleMasks HumaDutCsrNormalPort HumaDutCsrNormalBitMatch.
From Huma Require Import HumaDutPipelineZicsrBefore HumaDutPipelineZicsrBypass HumaDutPipelineZicsrSample.
From Huma Require Import HumaDutPipelineZicsrBuffered HumaDutCsrNormalPort.
Module PipelineZicsrPlain.
Import PipelineZicsrRetire.
Definition plain a:=existsb (Z.eqb a)
 [0x342;0x304;0x343;0x340;0x303;0x105;0x142;0x140;0x143;0x104;0x180;0xf14].
Definition readable a:=plain a || (a=?0x302).
Lemma read old a:readable a=true ->
 PipelineZicsrBypass.pending (PipelineZicsrRegisters.field a)=false /\
 PipelineZicsrReadState.normal old (PipelineZicsrRegisters.field a).
Proof.
 unfold readable,plain. rewrite orb_true_iff,existsb_exists.
 intros [(b&H&R)|R];apply Z.eqb_eq in R;subst a;[|split;[reflexivity|exact I]].
 cbn [In] in H. repeat destruct H as [<-|H];try contradiction;split;first [reflexivity|exact I].
Qed.
Lemma write old a:plain a=true ->
 (a=?0x344)||(a=?0x144)=false /\ PipelineZicsrSide.kept old a /\ PipelineZicsrBefore.masks old a.
Proof.
 unfold plain. rewrite existsb_exists. intros (b&H&R). apply Z.eqb_eq in R;subst a.
 assert (N:b<>0x344 /\ b<>0x144 /\ b<>0x301 /\ b<>0x302 /\ b<>0x305 /\
    b<>0x300 /\ b<>0x100 /\ b<>0x341 /\ b<>0x141) by (cbn [In] in H;lia).
 split;[rewrite orb_false_iff,!Z.eqb_neq;tauto|].
 unfold PipelineZicsrSide.kept,PipelineZicsrBefore.masks,PipelineZicsrBefore.matches. intuition congruence.
Qed.
Section Trace.
Variables (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let a:=bitSlice x 20 32.
Definition standard:=negb (bitSlice (word old 235483) 30 32=?2).
Definition bypass:=(bitSlice x 7 12=?0) || (standard && readable a).
Definition unchanged9:=negb (flag (env j) 6) ||
 Bool.eqb (Z.testbit (CsrNormalPort.result old) 9) (Z.testbit (word old 235487) 9).
Definition ordinary:=plain a || (a=?0x144) || ((a=?0x344) && unchanged9).
Definition direct:=if CsrPathRequest.write x then ordinary && negb (PipelineZicsrBefore.wide old x)
 else negb (flag old 57254).
Definition simple:=bypass && direct.
Definition bank:=if direct then Seip.stable (env j) old else
 if CsrPathRequest.write x then PipelineZicsrBefore.injection env s j
 else PipelineZicsrBuffered.retained old (env j).
Definition register_ok:=if bypass then True else PipelineZicsrReadState.returned env s j.
Definition result:=bank /\ register_ok.
Lemma registers:standard=true -> readable a=true -> PipelineZicsrReadState.returned env s j.
Proof.
 unfold standard. rewrite negb_true_iff. intros W V.
 destruct (read old a V) as [P G].
 unfold PipelineZicsrReadState.returned,PipelineZicsrReadState.visible. fold old i x a.
 rewrite P,W. exact (fun _=>G).
Qed.
Lemma read_exact:PipelineZicsrReadState.returned env s j <-> register_ok.
Proof.
 unfold register_ok. destruct bypass eqn:B;[|reflexivity].
 split;[auto|]. intros _. unfold bypass in B. apply orb_true_iff in B as [Z|R].
 - apply Z.eqb_eq in Z. intro NZ. contradiction.
 - apply andb_true_iff in R as [W V]. exact (registers W V).
Qed.
Lemma bank_exact:PipelineZicsrBefore.injection env s j <-> bank.
Proof.
 unfold bank,direct,PipelineZicsrBefore.injection. fold old i x a.
 destruct (CsrPathRequest.write x).
 - destruct (ordinary && negb (PipelineZicsrBefore.wide old x)) eqn:D;[|reflexivity].
   apply andb_true_iff in D as [P W]. apply negb_true_iff in W.
   unfold pending. fold a. rewrite W.
   unfold ordinary in P. rewrite !orb_true_iff in P.
   destruct P as [[P|S0]|M].
   + destruct (write old a P) as [G [U B]]. rewrite G. tauto.
   + apply Z.eqb_eq in S0. rewrite S0.
     change (PipelineZicsrPending.synchronized (env j) old x <-> Seip.stable (env j) old).
     unfold PipelineZicsrPending.synchronized. fold a. rewrite S0. reflexivity.
   + apply andb_true_iff in M as [M B]. rewrite M.
     unfold PipelineZicsrPending.synchronized,Seip.stable. fold a. rewrite M.
     unfold unchanged9 in B. destruct (flag (env j) 6).
     * cbn [negb orb] in B. rewrite (proj1 (Bool.eqb_true_iff _ _) B). reflexivity.
     * split;intros _ H;discriminate.
 - destruct (flag old 57254) eqn:D;[exact (PipelineZicsrBuffered.exact old D (env j))|reflexivity].
Qed.
Theorem exact:PipelineZicsrBefore.result env s j <-> result.
Proof. unfold PipelineZicsrBefore.result,result. rewrite bank_exact,read_exact. reflexivity. Qed.
Theorem clean:simple=true -> (PipelineZicsrBefore.result env s j <-> Seip.stable (env j) old).
Proof.
 unfold simple. rewrite andb_true_iff. intros [R B].
 rewrite exact. unfold result,bank,register_ok. rewrite R,B. tauto.
Qed.
End Trace.
End PipelineZicsrPlain.
