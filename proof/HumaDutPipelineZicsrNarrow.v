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
Module PipelineZicsrNarrow.
Import PipelineZicsrPlain.
Lemma observed_value d old a:Frame.observed d old -> plain a=true -> word old 235494=a ->
 CsrNormalPort.read_csr old=CsrPathReadFamily.value_at old (PipelineZicsrRegisters.field a).
Proof.
 intros H P U. pose proof (CsrNormalReadDut.bus d old H) as X. rewrite U in X.
 unfold plain in P. apply existsb_exists in P as (b&B&Z). apply Z.eqb_eq in Z;subst a.
 cbn [In] in B. repeat destruct B as [<-|B];try contradiction;
 cbn [Z.eqb Pos.eqb] in X;rewrite ?Z.lor_0_l,?Z.lor_0_r in X;rewrite X;try reflexivity.
 pose proof (CsrPathMachine.data d old H 235486 848 845 ltac:(vm_compute;auto)) as V.
 assert (R:Select.good d old 32 (node 235491) (word old 235491)) by exact (PhysicalPc.get _ _ H 235491 32 848 850 ltac:(vm_compute;auto)).
 exact (CsrWrite.same _ _ _ _ (CsrNormalData.wiring32 d old H 57209 8 916 _ _ (CsrNormalData.clear_bits _ _ _ _ _ _ V R)
   ltac:(vm_compute;reflexivity))).
Qed.
Lemma adjusted pins old a:plain a=true -> a<>0xf14 ->
 word old 323818=PipelineZicsrRaw.result old ->
 (PipelineZicsrRetire.adjusted pins old a <-> Seip.stable pins old).
Proof.
 intros P X R.
 assert (B:a<>0x344 /\ a<>0x144 /\ a<>0x301 /\ a<>0x302 /\ a<>0x305 /\
   a<>0x300 /\ a<>0x100 /\ a<>0x341 /\ a<>0x141).
 { unfold plain in P. apply existsb_exists in P as (b&I&V). apply Z.eqb_eq in V;subst b. cbn [In] in I. lia. }
 unfold PipelineZicsrRetire.adjusted,PipelineWideMasks.ok37,PipelineWideMasks.result.
 rewrite (proj2 (Z.eqb_neq _ _) (proj1 B)).
 split;[intros (_&_&_&_&_&S0);exact S0|]. intro S0.
 split;[unfold PipelineZicsrWideBank.agrees,PipelineZicsrWideBank.same;intuition congruence|].
 split.
 - intros f U. unfold CsrNormalBitMatch.target.
   rewrite (proj2 (Z.eqb_neq a 0x341) ltac:(tauto)),(proj2 (Z.eqb_neq a 0x141) ltac:(tauto)). exact R.
 - split;[unfold PipelineWideMasks.ok33;tauto|].
   split;[unfold PipelineWideMasks.ok38,PipelineWideMasks.result;rewrite R;auto|].
   split;[tauto|exact S0].
Qed.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let a:=bitSlice x 20 32.
Let f:=PipelineZicsrRegisters.field a.
Definition strip:=CsrPathRequest.write x && plain a && negb (bitSlice x 7 12=?0).
Definition result:=if strip then Seip.stable (env j) old /\
  (bitSlice (word old 235483) 30 32=2 -> CsrPathReadFamily.value_at old f=0)
 else PipelineZicsrEndpoints.result env s j.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis O:PipelineZicsrRetire.operation env s j.
Hypothesis Y:PipelineZicsrPermit.normal env s j.
Lemma visible:plain a=true -> bitSlice x 7 12<>0 ->
 (PipelineZicsrEndpoints.registers env s j <->
 (bitSlice (word old 235483) 30 32=2 -> CsrPathReadFamily.value_at old f=0)).
Proof.
 intros P Z. assert (Q:readable a=true) by (unfold readable;rewrite P;reflexivity).
 unfold PipelineZicsrEndpoints.registers,bypass,standard,PipelineZicsrReadState.visible.
 fold old i x a. rewrite (proj2 (Z.eqb_neq _ _) Z),Q,(proj1 (read old a Q)).
 destruct (Z.eqb_spec (bitSlice (word old 235483) 30 32) 2) as [B|B].
 - change (CsrPathReadFamily.value_at old f=0 <-> (bitSlice (word old 235483) 30 32=2 -> CsrPathReadFamily.value_at old f=0)). tauto.
 - change (True <-> (bitSlice (word old 235483) 30 32=2 -> CsrPathReadFamily.value_at old f=0)). tauto.
Qed.
Lemma bank_safe: CsrPathRequest.write x=true -> plain a=true ->
 (bitSlice (word old 235483) 30 32=2 -> CsrPathReadFamily.value_at old f=0) ->
 (bank env s j <-> Seip.stable (env j) old).
Proof.
 intros W P V. unfold bank,direct,ordinary,PipelineZicsrBefore.injection.
 fold old i x a. rewrite W,P. cbn [orb andb].
 destruct (PipelineZicsrBefore.wide old x) eqn:B;[|reflexivity].
 apply andb_true_iff in B as [B _]. apply Z.eqb_eq in B. specialize (V B).
 apply adjusted;[exact P| |].
 - destruct Y as [_ [_ U]]. unfold PipelineZicsrPermit.access,CsrPathPermit.deny in U.
   fold old i x a in U. intro R. rewrite R,W in U.
   rewrite !orb_false_iff in U. intuition discriminate.
 - destruct O as (E&T&K&Rest).
   pose proof (proj2 (PipelineZicsrRaw.linked _ _ _ _ L E N T K (Rest Y) W)) as D.
   destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
   pose proof (observed_value d old a H P D) as R. fold f in R.
   pose proof (CsrNormalPort.edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as U. fold old in U.
   rewrite U. unfold CsrNormalPort.result. rewrite R,V. reflexivity.
Qed.
Theorem exact:PipelineZicsrEndpoints.result env s j <-> result.
Proof.
 unfold result. destruct strip eqn:B;[|reflexivity].
 unfold strip in B. rewrite !andb_true_iff,negb_true_iff,Z.eqb_neq in B.
 destruct B as [[W P] Z]. unfold PipelineZicsrEndpoints.result. rewrite (visible P Z).
 split;intros [X V];split;[|exact V| |exact V].
 - exact (proj1 (bank_safe W P V) X).
 - exact (proj2 (bank_safe W P V) X).
Qed.
End Step.
End PipelineZicsrNarrow.
