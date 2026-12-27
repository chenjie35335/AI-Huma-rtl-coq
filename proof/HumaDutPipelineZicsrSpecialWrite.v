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
Module PipelineZicsrSpecialWrite.
Import CsrNormalPort CsrNormalBitMatch Bus.
Definition special a:=existsb (Z.eqb a) [0x300;0x100;0x301;0x302;0x305;0x341;0x141].
Lemma class a:special a=true ->
 a=0x300 \/ a=0x100 \/ a=0x301 \/ a=0x302 \/ a=0x305 \/ a=0x341 \/ a=0x141.
Proof.
 unfold special. rewrite existsb_exists. intros (b&H&V). apply Z.eqb_eq in V. subst b.
 cbn [In] in H. intuition congruence.
Qed.
Lemma value d old a:Frame.observed d old -> special a=true -> word old 235494=a ->
 read_csr old=CsrPathReadFamily.value_at old (PipelineZicsrRegisters.field a).
Proof.
 intros H P U. pose proof (CsrNormalReadDut.bus d old H) as X. rewrite U in X. clear U.
 destruct (class a P) as [Z|[Z|[Z|[Z|[Z|[Z|Z]]]]]];subst a; 
   cbn [Z.eqb Pos.eqb] in X;rewrite ?Z.lor_0_l,?Z.lor_0_r in X;rewrite X;try reflexivity.
 exact (CsrPathSStatus.packed (word old 235490)).
Qed.
Lemma vector q y:0<=y<2^32 ->
 (y=PipelineZicsrVector.masked q y <-> Z.testbit y 1=Z.testbit q 1).
Proof.
 intro Q. split.
 - intro L. apply (f_equal (fun z=>Z.testbit z 1)) in L. cbn beta in L.
   rewrite PipelineZicsrVector.pick in L by lia. exact L.
 - intro D. apply StatusBits.bounded;[exact Q| |].
   + unfold PipelineZicsrVector.masked.
     apply (HumaStoreChecker.bitwise_bounded Z.lor orb _ _ 32 Z.lor_spec eq_refl ltac:(lia));
       apply (StatusBits.bound _ _ 30 2);lia.
   + intros n B. rewrite PipelineZicsrVector.pick by lia.
     destruct (Z.eqb_spec (Z.of_nat n) 1) as [Y|Y];[now rewrite Y|reflexivity].
Qed.
Lemma traps old a:special a=true -> 0<=word old 323818<2^32 ->
 read_csr old=0 -> (a=0x341 -> word old 235484=0) ->
 word old 323818=CsrNormalPort.result old ->
 word old 323818=PipelineZicsrRaw.result old ->
 (PipelineZicsrWideTrap.matches old a <-> PipelineZicsrBefore.matches old a).
Proof.
 intros S0 B V M R D.
 
 unfold PipelineZicsrWideTrap.matches,PipelineZicsrBefore.matches.
 rewrite <-R,V,<-D.
 split.
 - intro H. split.
   + intro Z. subst a. specialize (H CsrPathTrapHeld.MEPC eq_refl).
     apply (proj1 (compare _ _ _ _ B)) in H. change (word old 323818 mod 4=0 mod 4). rewrite <-(M eq_refl). exact (proj1 H).
   + split;[|intros;reflexivity]. intro Z. subst a. specialize (H CsrPathTrapHeld.SEPC eq_refl).
     exact (proj1 (proj1 (compare _ _ _ _ B) H)).
 - intros (X&Y&_). intros f U.
   destruct f;cbn [CsrPathTrapHeld.bank BankPins.addr CsrNormalPins.csr39 CsrNormalPins.csr40
    CsrNormalPins.csr41 CsrNormalPins.csr45 CsrNormalPins.csr47 CsrNormalPins.csr48] in U;subst a;try reflexivity.
   + apply (proj2 (compare _ _ _ _ B)). split;[|reflexivity].
     change (word old 323818 mod 4=word old 235484 mod 4). rewrite (M eq_refl). exact (X eq_refl).
   + apply (proj2 (compare _ _ _ _ B)). split;[exact (Y eq_refl)|reflexivity].
Qed.
Definition ordinary old pins a:= PipelineZicsrSide.kept old a /\ PipelineZicsrBefore.masks old a /\ Seip.stable pins old.
Lemma adjusted old pins a:special a=true -> 0<=word old 323818<2^32 ->
 read_csr old=0 -> (a=0x341 -> word old 235484=0) ->
 word old 323818=CsrNormalPort.result old ->
 (PipelineZicsrRetire.adjusted pins old a <-> ordinary old pins a).
Proof.
 intros S0 B V M R. assert (D:word old 323818=PipelineZicsrRaw.result old).
 { rewrite R. unfold CsrNormalPort.result. rewrite V. reflexivity. }
 assert (N:a<>0x344 /\ a<>0x144 /\ a<>0x304 /\ a<>0x104 /\ a<>0x303 /\ a<>0xf14 /\
    a<>0x340 /\ a<>0x105 /\ a<>0x140 /\ a<>0x180) by (pose proof (class _ S0);lia).
 unfold PipelineZicsrRetire.adjusted,ordinary,PipelineZicsrBefore.masks.
 rewrite (traps old a S0 B V M R D).
 unfold PipelineZicsrWideBank.agrees,PipelineZicsrWideBank.same,PipelineWideMasks.ok33,PipelineWideMasks.ok37,
   PipelineWideMasks.ok38,PipelineWideMasks.result,PipelineZicsrSide.kept,PipelineZicsrDelegate.warl,Seip.stable.
 rewrite <-D,(proj2 (Z.eqb_neq _ _) (proj1 N)).
 rewrite (PipelineZicsrDelegate.merge _ _ B),(vector _ _ B),(PipelineStatusDelta.exact _ _ _).
 split.
 - intros ((Ke&_&_&Ve&De&_)&Tr&St&_&_&Se). exact (conj Ke (conj (conj De (conj Ve (conj St Tr))) Se)).
 - intros (Ke&(De&Ve&St&Tr)&Se).
   split.
   + refine (conj Ke (conj _ (conj _ (conj Ve (conj De _)))));tauto.
   + refine (conj Tr (conj St (conj _ (conj _ Se))));tauto.
Qed.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let a:=bitSlice x 20 32.
Let f:=PipelineZicsrRegisters.field a.
Let v:=CsrPathReadFamily.value_at old f.
Definition strip:=CsrPathRequest.write x && special a && negb (bitSlice x 7 12=?0).
Definition result:=if strip then ordinary old (env j) a /\ PipelineZicsrReadState.visible old f
 else PipelineZicsrPlainWrite.result env s j.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis O:PipelineZicsrRetire.operation env s j.
Hypothesis Y:PipelineZicsrPermit.normal env s j.
Hypothesis W:CsrPathRequest.write x=true.
Hypothesis S0:special a=true.
Hypothesis Z:bitSlice x 7 12<>0.
Lemma nonpending: PipelineZicsrBypass.pending f=false /\ PipelineZicsrRetire.pending x=false.
Proof.
 change (PipelineZicsrBypass.pending (PipelineZicsrRegisters.field a)=false /\
      (a=?0x344)||(a=?0x144)=false).
 destruct (class _ S0) as [->|[->|[->|[->|[->|[->| ->]]]]]];split;reflexivity.
Qed.
Lemma visible:PipelineZicsrEndpoints.registers env s j <-> PipelineZicsrReadState.visible old f.
Proof.
 pose proof O as (E&T&K&_).
 pose proof (proj2 (PipelineZicsrPermit.arbitration _ _ _ _ L E N T K) Y) as Arb.
 rewrite <- (PipelineZicsrEndpoints.read _ _ _ _ L N O Arb).
 unfold PipelineZicsrReadState.returned. fold old i x a f. rewrite (proj1 nonpending). tauto.
Qed.
Lemma physical:read_csr old=v.
Proof.
 destruct O as (E&T&K&Rest).
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 exact (value d old a H S0 (proj2 (PipelineZicsrRaw.linked _ _ _ _ L E N T K (Rest Y) W))).
Qed.
Lemma bank:PipelineZicsrReadState.visible old f ->
 (PipelineZicsrPlain.bank env s j <-> ordinary old (env j) a).
Proof.
 intro U. rewrite <-PipelineZicsrPlain.bank_exact.
 unfold PipelineZicsrBefore.injection. fold old i x a. rewrite W,(proj2 nonpending).
 destruct (PipelineZicsrBefore.wide old x) eqn:B;[|reflexivity].
 unfold PipelineZicsrReadState.visible in U. apply andb_true_iff in B as [B _].
 rewrite (proj1 nonpending),B in U. change (v=0) in U.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 apply adjusted;[exact S0|exact (proj1 (PhysicalPc.get d old H 323818 32 198 9 ltac:(vm_compute;auto)))|
    exact (eq_trans physical U)| |exact (CsrNormalPort.edge _ _ _ _ (DutEdge.previous _ _ _ _ L))].
 intro X. unfold v,f in U. rewrite X in U. exact U.
Qed.
Lemma effect:PipelineZicsrEndpoints.result env s j <-> ordinary old (env j) a /\ PipelineZicsrReadState.visible old f.
Proof.
 unfold PipelineZicsrEndpoints.result. rewrite visible.
 split;intros [R U];[exact (conj (proj1 (bank U) R) U)|exact (conj (proj2 (bank U) R) U)].
Qed.
End Step.
Theorem exact init env s j (L:DutTrace.legal init env s (S j)) (N:StqFastTypeQNoA.rv32im s j)
 (O:PipelineZicsrRetire.operation env s j) (Y:PipelineZicsrPermit.normal env s j):
 PipelineZicsrEndpoints.result env s j <-> result env s j.
Proof.
 unfold result. destruct (strip env s j) eqn:B;[|exact (PipelineZicsrPlainWrite.exact _ _ _ _ L N O Y)].
 unfold strip in B. rewrite !andb_true_iff,negb_true_iff,Z.eqb_neq in B.
 destruct B as [[W P] Z]. exact (effect _ _ _ _ L N O Y W P Z).
Qed.
End PipelineZicsrSpecialWrite.
