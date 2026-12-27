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
From Huma Require Import HumaDutPipelineZicsrEndpoints HumaDutPipelineZicsrPlain HumaDutPipelineZicsrRaw
 HumaDutCsrNormalReadDut HumaDutCsrPathMachine HumaDutCsrNormalData HumaDutCsrWrite HumaDutCsrPathReadFamily
 HumaDutPipelineZicsrRegisters HumaDutPipelineZicsrBypass HumaDutPipelineZicsrPermit HumaDutCsrPathPermit
 HumaDutCsrPathAccess HumaDutSeip HumaDutCsrNormalPort HumaDutTrapNextIrq.
From Huma Require Import HumaCsrChecker HumaDutPipelineZicsrNarrow HumaDutIrqDeleg HumaDutCsrPathMachineMask
 HumaDutCsrPathMachineHeld HumaDutCsrPathTrapHeld HumaDutCsrPathCommit HumaDutCsrPathAliasRead
 HumaDutCsrNormalPort HumaDutCsrPathSource HumaDutCsrPathZicsr HumaDutPipelineStoreMasks.
From Huma Require Import HumaDutPipelineZicsrPlainWrite HumaDutCsrPathSStatus HumaDutCsrNormalPins HumaDutBankPins HumaStoreChecker HumaDutStatusBits
 HumaDutPipelineZicsrVector HumaDutPipelineZicsrDelegate HumaDutPipelineZicsrSide.
From Huma Require Import HumaDutPipelineZicsrSpecialWrite.
From Huma Require Import HumaDutPipelineZicsrLowWrite HumaDutPipelineStatusData.
From Huma Require Import HumaDutPipelineZicsrDelegated HumaDutCsrPathReads HumaDutCsrPathWrite.
From Huma Require Import HumaDutPipelineZicsrStatusBits HumaDutPipelineZicsrExtWrite HumaDutStatusShadow.
From Huma Require Import HumaDutPipelineZicsrStatusWrite HumaDutPipelineZicsrStatusZero HumaDutPipelineStatusData.
From Huma Require Import HumaDutPipelineZicsrBlind HumaDutCsrNormalTrim.
From Huma Require Import HumaDutPipelineZicsrTail.
Module PipelineZicsrWrites.
Import CsrNormalPort CsrNormalBitMatch Bus.
Definition choose a no_rd:=
 (PipelineZicsrTail.group a && ((a=?0x301)||no_rd)) ||
 ((a=?0x300)||(a=?0x100)) || ((a=?0x344)||(a=?0x144)) ||
 (a=?0x302) || (PipelineZicsrLowWrite.group a && negb no_rd) ||
 PipelineZicsrPlain.plain a.
Lemma complete a:In a PipelineSeipKnownBus.addresses -> a<>0xf14 -> forall b,choose a b=true.
Proof.
 assert (Check:forallb (fun k=>(k=?0xf14)||(choose k true && choose k false))
    PipelineSeipKnownBus.addresses=true) by (vm_compute;reflexivity).
 intros A R b. pose proof (proj1 (forallb_forall _ _) Check a A) as H.
 cbn beta in H. rewrite (proj2 (Z.eqb_neq _ _) R),orb_false_l,andb_true_iff in H.
 destruct b;tauto.
Qed.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let a:=bitSlice x 20 32.
Let f:=PipelineZicsrRegisters.field a.
Let c:=CsrNormalImmediate.command x.
Let rd:=bitSlice x 7 12.
Let m:=(a=?0x300).
Let q:=word old 235490.
Let u:=if 4<=?LoadHistory.funct3 x then CsrNormalImmediate.zimm x else operand old.
Let y:=drive c u (if m then q else Z.land q 0x800de133).
Definition status:=Seip.stable (env j) old /\
 (if rd=?0 then
   if PipelineZicsrBefore.wide old x then PipelineZicsrStatusZero.valid m q y (drive c u 0)
   else PipelineZicsrBlind.normal env s j
  else PipelineZicsrStatusWrite.valid m q c u /\ PipelineZicsrReadState.visible old f).
Definition plain:=Seip.stable (env j) old /\
 (bitSlice (word old 235483) 30 32=2 ->
   if rd=?0 then (c<>1 -> PipelineZicsrPlainWrite.covers old (CsrPathReadFamily.value_at old f))
   else CsrPathReadFamily.value_at old f=0).
Definition lowbit:=Seip.stable (env j) old /\
 (c<>3 -> PipelineZicsrLowWrite.clean a (operand old)) /\ PipelineZicsrReadState.visible old f.
Definition writes:=
 if PipelineZicsrTail.group a then
   if (a=?0x301)||(rd=?0) then PipelineZicsrTail.reduced env s j else lowbit
 else if (a=?0x300)||(a=?0x100) then status
 else if (a=?0x344)||(a=?0x144) then PipelineZicsrExtWrite.reduced env s j /\ PipelineZicsrEndpoints.registers env s j
 else if a=?0x302 then PipelineZicsrDelegated.reduced env s j
 else plain.
Definition result:=if CsrPathRequest.write x then writes else PipelineZicsrEndpoints.result env s j.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis O:PipelineZicsrRetire.operation env s j.
Hypothesis Y:PipelineZicsrPermit.normal env s j.
Lemma covered:CsrPathRequest.write x=true -> forall b,choose a b=true.
Proof.
 intro W. apply complete;[exact (proj2 (proj2 (proj2 O)) Y)|].
 intro H. destruct Y as [_ [_ U]]. unfold PipelineZicsrPermit.access,CsrPathPermit.deny in U.
 fold old i x a in U. rewrite H,W in U. rewrite !orb_false_iff in U. intuition discriminate.
Qed.
Theorem exact:PipelineZicsrEndpoints.result env s j <-> result.
Proof.
 unfold result. destruct (CsrPathRequest.write x) eqn:W;[|reflexivity].
 rewrite (PipelineZicsrTail.exact _ _ _ _ L N O Y).
 unfold PipelineZicsrTail.result,PipelineZicsrTail.strip,PipelineZicsrBlind.result,PipelineZicsrBlind.strip,
   PipelineZicsrStatusWrite.result,PipelineZicsrStatusWrite.strip,PipelineZicsrExtWrite.result,
   PipelineZicsrExtWrite.strip,PipelineZicsrDelegated.result,PipelineZicsrDelegated.strip,
   PipelineZicsrLowWrite.result,PipelineZicsrLowWrite.strip,PipelineZicsrSpecialWrite.result,
   PipelineZicsrSpecialWrite.strip,PipelineZicsrPlainWrite.result,PipelineZicsrPlainWrite.reduce,
   PipelineZicsrRetire.pending,writes,status,plain,lowbit.
 fold old i x a rd c f m q u y. rewrite W,!andb_true_l.
 pose proof (covered W (rd=?0)) as C. unfold choose in C.
 assert (T:PipelineZicsrTail.group a=true ->
  (a=?0x300)||(a=?0x100)=false /\ (a=?0x344)||(a=?0x144)=false /\
  (a=?0x302)=false /\ ((a=?0x301)=false -> PipelineZicsrLowWrite.group a=true)).
 { intro U. destruct (PipelineZicsrTail.class _ U) as [->|[->|[->| ->]]];repeat split;try discriminate;reflexivity. }
 destruct (PipelineZicsrTail.group a) eqn:G.
 - destruct ((a=?0x301)||(rd=?0)) eqn:B;[reflexivity|].
   apply orb_false_iff in B as [H K]. destruct (T eq_refl) as [P [R [J D]]].
   unfold m. rewrite P,R,J,(D H),K. reflexivity.
 - cbn [andb orb] in C |- *. unfold m.
   destruct ((a=?0x300)||(a=?0x100)) eqn:M;[destruct (rd=?0);reflexivity|].
   destruct ((a=?0x344)||(a=?0x144)) eqn:P;[reflexivity|].
   destruct (a=?0x302) eqn:D;[reflexivity|].
   assert (Z:PipelineZicsrLowWrite.group a=false /\ PipelineZicsrSpecialWrite.special a=false).
   { split.
     - destruct (PipelineZicsrLowWrite.group a) eqn:F;[|reflexivity].
       unfold PipelineZicsrLowWrite.group in F. unfold PipelineZicsrTail.group in G. 
       rewrite !orb_true_iff,!Z.eqb_eq in F. rewrite !orb_false_iff,!Z.eqb_neq in G. tauto.
     - destruct (PipelineZicsrSpecialWrite.special a) eqn:F;[|reflexivity].
       unfold PipelineZicsrTail.group in G. rewrite !orb_false_iff,!Z.eqb_neq in G. rewrite orb_false_iff,!Z.eqb_neq in M. apply Z.eqb_neq in D.
       pose proof (PipelineZicsrSpecialWrite.class _ F). tauto. }
   destruct Z as [A B]. rewrite A,B. unfold m in C. rewrite ?M,?P,?D,A in C.
   change (PipelineZicsrPlain.plain a=true) in C. rewrite C. reflexivity.
Qed.
End Step.
End PipelineZicsrWrites.
