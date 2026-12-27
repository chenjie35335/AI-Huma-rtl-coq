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
Module PipelineZicsrStatusWrite.
Import CsrNormalPort CsrNormalBitMatch Bus PipelineZicsrStatusBits.
Lemma pieces y:
 Z.land y 0x8001e051=0 <-> Z.land y 0x1e051=0 /\ Z.testbit y 31=false.
Proof.
 change 0x8001e051 with (Z.lor 0x1e051 (2^31)).
 rewrite Z.land_lor_distr_r. split.
 - intro B. split.
   + apply (f_equal (fun z=>Z.land z 0x1e051)) in B. cbn beta in B.
     rewrite Z.land_lor_distr_l,<- !Z.land_assoc,Z.land_0_l in B.
     change (Z.lor (Z.land y 0x1e051) (Z.land y 0)=0) in B. now rewrite Z.land_0_r,Z.lor_0_r in B.
   + apply (f_equal (fun z=>Z.testbit z 31)) in B. cbn beta in B.
     rewrite Z.lor_spec,!Z.land_spec,Z.bits_0 in B. change (Z.testbit 0x1e051 31) with false in B.
     change (Z.testbit (2^31) 31) with true in B. now rewrite andb_true_r,andb_false_r,orb_false_l in B.
 - intros [B C]. rewrite B,Z.lor_0_l. apply Z.bits_inj'. intros n N. rewrite Z.land_spec,Z.pow2_bits_eqb,Z.bits_0 by lia.
   destruct (Z.eqb_spec 31 n) as [<-|];[rewrite C;reflexivity|apply andb_false_r].
Qed.
Lemma reserved x:StatusShadow.hidden x=0 -> Z.testbit x 6=false ->
 Z.land x 0x8001e051=0 /\ StatusBits.field x 13 2=0.
Proof.
 intros H B. unfold StatusShadow.hidden in H.
 assert (Q:forall n,Z.testbit 0xff81e615 n=true -> Z.testbit x n=false).
 { intros n N. apply (f_equal (fun z=>Z.testbit z n)) in H. cbn beta in H.
   now rewrite Z.land_spec,N,andb_true_r,Z.bits_0 in H. }
 split.
 - change 0x8001e051 with (Z.lor (Z.land 0xff81e615 0x8001e011) (2^6)).
   rewrite Z.land_lor_distr_r,Z.land_assoc,H,Z.land_0_l,Z.lor_0_l.
   apply Z.bits_inj'. intros n N. rewrite Z.land_spec,Z.pow2_bits_eqb,Z.bits_0 by lia.
   destruct (Z.eqb_spec 6 n) as [<-|];[rewrite B;reflexivity|apply andb_false_r].
 - change 0 with (StatusBits.field 0 13 2). apply field2;[lia|apply (Q 13 eq_refl)|apply (Q 14 eq_refl)].
Qed.
Definition valid m x c u:=
 let y:=drive c u (if m:bool then x else Z.land x 0x800de133) in
 if m then (c<>3 -> Z.land u 0x8001e051=0) /\ StatusBits.field y 11 2<>2
 else Z.land y 0x18011=Z.land x 0x18011 /\ StatusBits.field x 11 2<>2 /\
      Z.testbit y 31=(StatusBits.field y 13 2=?3).
Lemma reduce m x c u:Z.testbit x 6=false -> (m=true -> StatusShadow.hidden x=0) ->
 (PipelineStatusDelta.agrees m x (drive c u (if m then x else Z.land x 0x800de133)) <->
 valid m x c u).
Proof.
 intros B V. rewrite (PipelineZicsrStatusBits.exact _ _ _ B V).
 destruct m;[|reflexivity]. destruct (reserved x (V eq_refl) B) as [R F].
 unfold valid,checks,balance. cbn beta iota. rewrite F.
 assert (C:Z.land (drive c u x) 0x8001e051=0 <-> (c<>3 -> Z.land u 0x8001e051=0)).
 { unfold drive. destruct (Z.eqb_spec c 2) as [E|E].
   - rewrite Z.land_lor_distr_l,R,Z.lor_0_r. split;[auto|intro U;apply U;lia].
   - destruct (Z.eqb_spec c 3);[rewrite <-Z.land_assoc,R,Z.land_0_r;intuition congruence|tauto]. }
 rewrite pieces in C. change (0=?3) with false. tauto.
Qed.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let a:=bitSlice x 20 32.
Let m:=a=?0x300.
Let q:=word old 235490.
Let c:=CsrNormalImmediate.command x.
Let mask:=if 4<=?LoadHistory.funct3 x then CsrNormalImmediate.zimm x else operand old.
Let f:=PipelineZicsrRegisters.field a.
Definition strip:=CsrPathRequest.write x && ((a=?0x300)||(a=?0x100)) && negb (bitSlice x 7 12=?0).
Definition result:=if strip then Seip.stable (env j) old /\ valid m q c mask /\
 PipelineZicsrReadState.visible old f else PipelineZicsrExtWrite.result env s j.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis O:PipelineZicsrRetire.operation env s j.
Hypothesis Y:PipelineZicsrPermit.normal env s j.
Hypothesis W:CsrPathRequest.write x=true.
Hypothesis A:a=0x300 \/ a=0x100.
Lemma special:PipelineZicsrSpecialWrite.special a=true.
Proof. destruct A as [->| ->];reflexivity. Qed.
Lemma ordinary:PipelineZicsrSpecialWrite.ordinary old (env j) a <->
 PipelineStatusDelta.agrees m q (word old 323818) /\ Seip.stable (env j) old.
Proof.
 unfold PipelineZicsrSpecialWrite.ordinary,PipelineZicsrSide.kept,PipelineZicsrBefore.masks,
    PipelineZicsrBefore.matches,m,q.
 split.
 - intros (_&(_&_&D&_)&S0). exact (conj (D A) S0).
 - intros [D S0]. split;[intuition congruence|]. split;[|exact S0].
   refine (conj _ (conj _ (conj (fun _=>D) _)));intuition congruence.
Qed.
Lemma edit:PipelineZicsrReadState.visible old f ->
 (PipelineStatusDelta.agrees m q (word old 323818) <-> valid m q c mask).
Proof.
 intro V.
 pose proof (PipelineZicsrSpecialWrite.physical _ _ _ _ L N O Y W special) as Q. fold old i x a f in Q.
 pose proof (CsrNormalPort.edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as R.
 change (word old 323818=drive (ctrl old) (operand old) (read_csr old)) in R.
 pose proof (PipelineZicsrPlainWrite.command _ _ _ _ L N O Y W) as C. fold old i x c in C.
 pose proof (PipelineZicsrDelegated.issued _ _ _ _ L N O Y W) as U. fold old i x in U.
 assert (J:read_csr old=if m then q else Z.land q 0x800de133).
 { rewrite Q. unfold f,m. destruct A as [->| ->];reflexivity. }
 rewrite R,C,U,J. apply reduce.
 - pose proof (CsrPathCommit.positive _ _ _ _ L (proj1 O)) as H.
   pose proof (DutEdge.previous _ _ _ _ L) as P. destruct j;[contradiction|exact (six _ _ _ _ P)].
 - unfold m. rewrite Z.eqb_eq. intro E. unfold f,PipelineZicsrReadState.visible in V. rewrite E in V.
   destruct (bitSlice (word old 235483) 30 32=?2).
   + change (q=0) in V. rewrite V. reflexivity.
   + exact V.
Qed.
Lemma report: bitSlice x 7 12<>0 ->
 (PipelineZicsrEndpoints.result env s j <-> Seip.stable (env j) old /\ valid m q c mask /\ PipelineZicsrReadState.visible old f).
Proof.
 intro Z. rewrite (PipelineZicsrSpecialWrite.effect _ _ _ _ L N O Y W special Z). fold old i x a f.
 rewrite ordinary. split.
 - intros [[G S0] V]. exact (conj S0 (conj (proj1 (edit V) G) V)).
 - intros [S0 [G V]]. exact (conj (conj (proj2 (edit V) G) S0) V).
Qed.
End Step.
Theorem exact init env s j (L:DutTrace.legal init env s (S j)) (N:StqFastTypeQNoA.rv32im s j)
 (O:PipelineZicsrRetire.operation env s j) (Y:PipelineZicsrPermit.normal env s j):
 PipelineZicsrEndpoints.result env s j <-> result env s j.
Proof.
 unfold result. destruct (strip env s j) eqn:B;[|exact (PipelineZicsrExtWrite.exact _ _ _ _ L N O Y)].
 unfold strip in B. rewrite !andb_true_iff,orb_true_iff,!Z.eqb_eq,negb_true_iff,Z.eqb_neq in B.
 destruct B as [[W A] Z]. exact (report _ _ _ _ L N O Y W A Z).
Qed.
End PipelineZicsrStatusWrite.
