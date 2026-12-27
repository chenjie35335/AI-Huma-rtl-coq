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
Module PipelineZicsrLowWrite.
Import CsrNormalPort Bus.
Definition group a:=(a=?0x305)||(a=?0x341)||(a=?0x141).
Lemma special a:group a=true -> PipelineZicsrSpecialWrite.special a=true.
Proof. unfold group. rewrite !orb_true_iff,!Z.eqb_eq. intros [[->| ->]| ->];reflexivity. Qed.
Lemma low old n:0<=n -> read_csr old mod 2^n=0 ->
 (CsrNormalPort.result old mod 2^n=0 <-> (ctrl old<>3 -> operand old mod 2^n=0)).
Proof.
 intros N R. rewrite <- Z.land_ones in R by lia.
 rewrite <- !Z.land_ones by lia.
 unfold CsrNormalPort.result.
 destruct (Z.eqb_spec (ctrl old) 2) as [Q|Q].
 - rewrite Z.land_lor_distr_l,R,Z.lor_0_r. split;[auto|intro H;apply H;lia].
 - destruct (Z.eqb_spec (ctrl old) 3) as [U|U].
   + rewrite <-Z.land_assoc,R,Z.land_0_r. intuition congruence.
   + tauto.
Qed.
Lemma mtvec old:Z.testbit (read_csr old) 1=false ->
 (Z.testbit (CsrNormalPort.result old) 1=false <-> (ctrl old<>3 -> Z.testbit (operand old) 1=false)).
Proof.
 intro R. unfold CsrNormalPort.result.
 destruct (Z.eqb_spec (ctrl old) 2) as [Q|Q].
 - rewrite Z.lor_spec,R,orb_false_r. split;[auto|intro H;apply H;lia].
 - destruct (Z.eqb_spec (ctrl old) 3) as [U|U].
   + rewrite Z.land_spec,R,andb_false_r. intuition congruence.
   + tauto.
Qed.
Definition clean a u:=if a=?0x305 then Z.testbit u 1=false else u mod (if a=?0x341 then 4 else 2)=0.
Definition aligned old a:= if a=?0x141 then
 word old 235476 mod (if bitSlice (word old 235483) 2 3=?0 then 4 else 2)=0 else
 clean a (CsrPathReadFamily.value_at old (PipelineZicsrRegisters.field a)).
Lemma spec old a:group a=true ->
 PipelineZicsrReadState.visible old (PipelineZicsrRegisters.field a) -> aligned old a.
Proof.
 unfold group. rewrite !orb_true_iff,!Z.eqb_eq.
 intros [[->| ->]| ->];unfold PipelineZicsrReadState.visible,aligned;
   destruct (bitSlice (word old 235483) 30 32=?2);try exact (fun x=>x).
 - change (word old 235475=0 -> Z.testbit (word old 235475) 1=false). intros ->;reflexivity.
 - change (word old 235484=0 -> word old 235484 mod 4=0). intros ->;reflexivity.
 - change (word old 235476=0 -> word old 235476 mod (if bitSlice (word old 235483) 2 3=?0 then 4 else 2)=0).
   intros ->. destruct (bitSlice (word old 235483) 2 3=?0);reflexivity.
Qed.
Lemma sepc q c:q mod (if c:bool then 4 else 2)=0 ->
 q mod 2=0 /\ (c=true -> Z.testbit q 1=false).
Proof.
 destruct c;[|intro H;split;[exact H|discriminate]].
 intro H. change (q mod 4=0) in H. pose proof (Z.div_mod q 4 ltac:(lia)) as Q.
 split;[apply Z.mod_divide;[lia|exists (2*(q/4));lia]|]. intro. replace q with (q/4*2^2) by lia.
 rewrite <-Z.shiftl_mul_pow2,Z.shiftl_spec_low by lia. reflexivity.
Qed.
Lemma ordinary old pins a:group a=true -> PipelineZicsrReadState.visible old (PipelineZicsrRegisters.field a) ->
 read_csr old=CsrPathReadFamily.value_at old (PipelineZicsrRegisters.field a) ->
 word old 323818=CsrNormalPort.result old ->
 (PipelineZicsrSpecialWrite.ordinary old pins a <->
  Seip.stable pins old /\ (ctrl old<>3 -> clean a (operand old))).
Proof.
 intros G U R W. pose proof (spec old a G U) as B.
 unfold PipelineZicsrSpecialWrite.ordinary,PipelineZicsrSide.kept,PipelineZicsrBefore.masks,
    PipelineZicsrBefore.matches. rewrite W.
 unfold group in G. rewrite !orb_true_iff,!Z.eqb_eq in G.
 destruct G as [[G|G]|G];clear U;subst a.
 - change (Z.testbit (word old 235475) 1=false) in B.
   change (read_csr old=word old 235475) in R.
   rewrite B,(mtvec old ltac:(rewrite R;exact B)).
   change (clean 0x305 (operand old)) with (Z.testbit (operand old) 1=false).
   intuition congruence.
 - change (word old 235484 mod 4=0) in B.
   change (read_csr old=word old 235484) in R.
   rewrite R,B.
   pose proof (low old 2 ltac:(lia) ltac:(rewrite R;exact B)) as H.
   change (CsrNormalPort.result old mod 4=0 <-> (ctrl old<>3 -> clean 0x341 (operand old))) in H.
   rewrite H. intuition congruence.
 - change (word old 235476 mod (if bitSlice (word old 235483) 2 3=?0 then 4 else 2)=0) in B.
   change (read_csr old=word old 235476) in R.
   rewrite <-R in B. destruct (sepc _ _ B) as [H T].
   pose proof (low old 1 ltac:(lia) H) as J.
   change (CsrNormalPort.result old mod 2=0 <-> (ctrl old<>3 -> clean 0x141 (operand old))) in J.
   rewrite J. intuition congruence.
Qed.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let a:=bitSlice x 20 32.
Let f:=PipelineZicsrRegisters.field a.
Definition strip:=CsrPathRequest.write x && group a && negb (bitSlice x 7 12=?0).
Definition result:=if strip then Seip.stable (env j) old /\
 (CsrNormalImmediate.command x<>3 -> clean a (operand old)) /\
 PipelineZicsrReadState.visible old f
 else PipelineZicsrSpecialWrite.result env s j.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis O:PipelineZicsrRetire.operation env s j.
Hypothesis Y:PipelineZicsrPermit.normal env s j.
Theorem exact:PipelineZicsrEndpoints.result env s j <-> result.
Proof.
 unfold result. destruct strip eqn:B;[|exact (PipelineZicsrSpecialWrite.exact _ _ _ _ L N O Y)].
 unfold strip in B. rewrite !andb_true_iff,negb_true_iff,Z.eqb_neq in B.
 destruct B as [[W P] Z]. pose proof (special a P) as S0.
 rewrite (PipelineZicsrSpecialWrite.effect _ _ _ _ L N O Y W S0 Z). fold old i x a f.
 pose proof (PipelineZicsrSpecialWrite.physical _ _ _ _ L N O Y W S0) as Q.
 pose proof (CsrNormalPort.edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as R.
 pose proof (PipelineZicsrPlainWrite.command _ _ _ _ L N O Y W) as C. fold old i x in C. rewrite <-C.
 split.
 - intros [D V]. destruct (proj1 (ordinary old (env j) a P V Q R) D) as [G M]. exact (conj G (conj M V)).
 - intros (G&M&V). exact (conj (proj2 (ordinary old (env j) a P V Q R) (conj G M)) V).
Qed.
End Step.
End PipelineZicsrLowWrite.
