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
From Huma Require Import HumaDutPipelineZicsrWrites HumaDutPrf HumaDutArb HumaDutPrfBank
 HumaDutArbReplay HumaDutStqDataProducer HumaDutStqDataForward HumaDutPipelineZicsrResult
 HumaDutPipelineZicsrValue HumaDutPipelineZicsrPins HumaDutCsrPathAliasWindow HumaDutCsrPathReadBanks HumaDutCsrPathHeld.
From Huma Require Import HumaDutPipelineZicsrReads HumaDutCsrPathPendingHold HumaDutCsrPathGroupDone
 HumaDutCsrPathCompletion HumaDutWbRobNonzero HumaDutGprLast HumaDutPipelineSeipOwner HumaDutCsrPathGprRoute.
From Huma Require Import HumaDutPipelineZicsrPulse HumaDutPipelineLastHit HumaDutPipelineLsu HumaDutGprLastPath
 HumaDutCsrPathClassHistory HumaDutWbRobTransition HumaDutWbRobExclusive HumaDutRobDonePhysical HumaDutArbResults
 HumaDutArbIssue HumaDutArbExec HumaDutRobDoneIndex.
From Huma Require Import HumaDutPipelineZicsrTiming.
From Huma Require Import HumaDutPipelineZicsrMasks HumaDutTrapNextWrite HumaDutStatusRoute.
Module PipelineZicsrIdle.
Import Bus CsrNormalBitMatch CsrNormalPort.
Local Open Scope Z_scope.
Definition stored a:=PipelineZicsrBuffered.prior a.
Definition address old:=word old 235494.
Definition external pins old:=Seip.stable pins old.
Definition soft pins old a:=
 if a=?0x344 then if flag pins 6 then 0x22 else 0x222
 else if a=?0x144 then Z.land (word old 235491) 2 else 0.
Definition affected pins old a:=
 if a=?0x300 then 0x807ff9bb else if a=?0x100 then 0x800de133 else
 if a=?0x304 then 0xaaa else if a=?0x104 then Z.land (word old 235491) 0x222 else
 if a=?0x303 then 0x222 else if stored a=?0 then soft pins old a else -1.
Definition delta old a:=
 let q:=PipelineZicsrMasks.prior old a in
 Z.lxor q (drive (ctrl old) (operand old) q).
Definition changes pins old:=
 if flag old 57254 then Z.land (delta old (address old)) (affected pins old (address old)) else 0.
Definition idle pins old:=external pins old /\ changes pins old=0.
Lemma zero q v m:Z.land (Z.lxor q v) m=0 <-> Z.land q m=Z.land v m.
Proof.
 split;intro H;apply Z.bits_inj;intro n;apply (f_equal (fun z=>Z.testbit z n)) in H;
 cbn beta in H;rewrite !Z.land_spec,?Z.lxor_spec,?Z.bits_0 in H;rewrite !Z.land_spec,?Z.lxor_spec,?Z.bits_0;
 destruct (Z.testbit m n),(Z.testbit q n),(Z.testbit v n);reflexivity || discriminate.
Qed.
Lemma single q v b:0<=b -> (Z.land q (2^b)=Z.land v (2^b) <-> Z.testbit q b=Z.testbit v b).
Proof.
 intro B. split.
 - intro H. apply (f_equal (fun z=>Z.testbit z b)) in H. cbn beta in H.
   rewrite !Z.land_spec,Z.pow2_bits_true,!andb_true_r in H by lia. exact H.
 - intro H. apply Z.bits_inj'. intros i I. rewrite !Z.land_spec,Z.pow2_bits_eqb by lia.
   destruct (Z.eqb_spec b i) as [<-|Y];[rewrite H|rewrite !andb_false_r];reflexivity.
Qed.
Lemma pair q v a b:Z.land q (Z.lor a b)=Z.land v (Z.lor a b) <->
 Z.land q a=Z.land v a /\ Z.land q b=Z.land v b.
Proof.
 split.
 - intro H. split;apply Z.bits_inj;intro n;apply (f_equal (fun z=>Z.testbit z n)) in H;
   cbn beta in H;rewrite !Z.land_spec,Z.lor_spec in H;rewrite !Z.land_spec;
   destruct (Z.testbit a n),(Z.testbit b n);auto;now rewrite !andb_false_r.
 - intros [A B]. now rewrite !Z.land_lor_distr_r,A,B.
Qed.
Lemma bank a old:stored a<>0 ->
 (PipelineZicsrPlain.plain a=true \/ PipelineZicsrSpecialWrite.special a=true) /\
 PipelineZicsrMasks.prior old a=word old (stored a).
Proof.
 assert (Keys:forall k,stored k<>0 -> In k
   [0x301;0xf14;0x340;0x305;0x302;0x303;0x105;0x140;0x180;0x341;0x342;0x343;0x142;0x141;0x143]).
 { intro k. unfold stored,PipelineZicsrBuffered.prior. repeat match goal with
   | |-context[match ?t with _=>_ end] => destruct t;try solve [intros U;contradiction U;reflexivity]
   end;cbn [In];intuition discriminate. }
 intro B. pose proof (Keys _ B) as R. cbn [In] in R.
 repeat destruct R as [D|R];try contradiction. all:rewrite <-D;split;[first [left;reflexivity|right;reflexivity]|reflexivity].
Qed.
Section Circuit.
Variables d old pins:State.
Hypothesis H:observed d old.
Hypothesis V:IrqDeleg.valid old.
Hypothesis F:flag old 57254=true.
Hypothesis R:word old 323818=CsrNormalPort.result old.
Let a:=address old.
Let v:=word old 323818.
Let q:=word old 235487.
Lemma mideleg:a=0x303 -> word old 57389=Z.land v 0x222.
Proof.
 intro E. assert (D:TrapNextIrq.dw old=true) by exact (proj2 (PipelineZicsrBuffered.selected old F _) E).
 pose proof (TrapNextIrq.mid_drive d old H V) as X.
 pose proof (ReadRoute.bit_value _ _ _ _ (proj2 (proj2 (TrapNextIrq.gates d old H)))) as J.
 unfold TrapNextIrq.delegates in X. rewrite (IrqDeleg.update d old H),J,D in X. exact X.
Qed.
Lemma read k:a=k -> PipelineZicsrPlain.plain k=true \/ PipelineZicsrSpecialWrite.special k=true ->
 read_csr old=PipelineZicsrMasks.prior old k.
Proof.
 intros E [B|B];[exact (PipelineZicsrNarrow.observed_value d old k H B E)|exact (PipelineZicsrSpecialWrite.value d old k H B E)].
Qed.
Lemma changed k m:a=k -> read_csr old=PipelineZicsrMasks.prior old k ->
 (Z.land (delta old k) m=0 <-> Z.land (PipelineZicsrMasks.prior old k) m=Z.land v m).
Proof.
 intros _ B. unfold delta,v. cbv zeta. rewrite zero,R. unfold CsrNormalPort.result. rewrite B. reflexivity.
Qed.
Lemma pending:PipelineZicsrBuffered.pins_ok old pins <-> external pins old /\ Z.land (delta old a) (soft pins old a)=0.
Proof.
 unfold PipelineZicsrBuffered.pins_ok. fold (address old) a.
 destruct ((a=?0x344)||(a=?0x144)) eqn:B.
 2:{ apply orb_false_iff in B as [C D]. unfold soft. rewrite C,D,Z.land_0_r. unfold external. split;[intros;split;auto|intros [S0 _];exact S0]. }
 unfold PipelineZicsrReadPending.same_bits,CsrPathWrite.pending,CsrPathWrite.machine,
    CsrPathWrite.supervisor,CsrReadonly.write,external,Seip.stable.
 cbv zeta. rewrite F,!andb_true_l. fold (address old) a q. rewrite B,!CsrPathWrite.put_bit by lia.
 apply orb_true_iff in B as [B|B];apply Z.eqb_eq in B.
 - assert (T:read_csr old=PipelineZicsrMasks.prior old 0x344).
   { pose proof (CsrNormalReadDut.bus d old H) as X. unfold a,address in B. rewrite B in X.
     cbn [Z.eqb Pos.eqb] in X. rewrite ?Z.lor_0_l,?Z.lor_0_r in X. exact X. }
   rewrite B,(changed _ _ B T). unfold soft,v. rewrite R.
   change (PipelineZicsrMasks.prior old 0x344) with q.
   change (CsrPathWrite.mask old (0x344=?0x344)) with 0xaaa.
   cbn [Z.eqb Pos.eqb]. change (Z.testbit 0xaaa 1) with true.
   change (Z.testbit 0xaaa 5) with true. change (Z.testbit 0xaaa 9) with true.
   destruct (flag pins 6);cbn beta iota;
    change 0x222 with (Z.lor 0x22 (2^9));change 0x22 with (Z.lor (2^1) (2^5));
    rewrite !pair,!single by lia;intuition congruence.
 - pose proof (CsrPathReads.supervisor_dut _ _ H (proj2 (PipelineZicsrBuffered.selected old F _) B)) as T.
   change (read_csr old=PipelineZicsrMasks.prior old 0x144) in T.
   rewrite B,(changed _ _ B T). unfold soft,v. rewrite R.
   change (CsrPathWrite.mask old (0x144=?0x344)) with (CsrPathWrite.deleg old).
   change (PipelineZicsrMasks.prior old 0x144) with (Z.land (Z.land q 0x222) (word old 235491)).
   cbn [Z.eqb Pos.eqb]. unfold CsrPathWrite.deleg.
   assert (J:Z.land (word old 235491) 2=if Z.testbit (word old 235491) 1 then 2 else 0).
   { destruct (Z.testbit (word old 235491) 1) eqn:D.
     - apply (proj2 (single _ 2 1 ltac:(lia))). now rewrite D.
     - apply (proj2 (single _ 0 1 ltac:(lia))). now rewrite D. }
   rewrite J. destruct (Z.testbit (word old 235491) 1) eqn:D.
   + rewrite (single _ _ 1 ltac:(lia)),!Z.land_spec,D. change (Z.testbit 0x222 1) with true.
     rewrite !andb_true_r. destruct (flag pins 6);cbn;intuition congruence.
   + rewrite !Z.land_0_r. destruct (flag pins 6);cbn;intuition congruence.
Qed.
Lemma no_other:stored a<>0 -> a<>0x300 /\ a<>0x100 /\ a<>0x304 /\ a<>0x104 /\ a<>0x344 /\ a<>0x144.
Proof. intro K. repeat split;intro B;rewrite B in K;contradiction K;reflexivity. Qed.
Lemma full:stored a<>0 -> (PipelineZicsrBuffered.stable old <-> Z.land (delta old a) (affected pins old a)=0).
Proof.
 intro K. destruct (bank a old K) as [N Q]. pose proof (read a eq_refl N) as U.
 rewrite (changed _ _ eq_refl U),Q.
 destruct (no_other K) as (B&C&D&E&_). unfold affected.
 rewrite (proj2 (Z.eqb_neq _ _) B),(proj2 (Z.eqb_neq _ _) C),(proj2 (Z.eqb_neq _ _) D),
    (proj2 (Z.eqb_neq _ _) E),(proj2 (Z.eqb_neq _ _) K).
 change ((stored a<>0 -> (if a=?0x303 then word old 57389 else v)=word old (stored a)) <->
    Z.land (word old (stored a)) (if a=?0x303 then 0x222 else -1)=Z.land v (if a=?0x303 then 0x222 else -1)).
 destruct (Z.eqb_spec a 0x303) as [A|A].
 - rewrite (mideleg A). change (Z.land (word old 235491) 0x222=word old 235491) in V.
   rewrite A in K |- *.
   change ((stored 0x303<>0 -> Z.land v 0x222=word old 235491) <-> Z.land (word old 235491) 0x222=Z.land v 0x222).
   rewrite V. intuition congruence.
 - rewrite !Z.land_m1_r. intuition congruence.
Qed.
Lemma aliases:stored a=0 ->
 (PipelineZicsrBuffered.aliases old /\ Z.land (delta old a) (soft pins old a)=0 <->
   Z.land (delta old a) (affected pins old a)=0).
Proof.
 intro K. unfold PipelineZicsrBuffered.aliases,StatusRoute.same_bits,TrapNextWrite.mask_val,TrapNextIrq.mask.
 fold (address old) a v. unfold affected. rewrite K,Z.eqb_refl.
 assert (J:a<>0x303) by (intro B;rewrite B in K;discriminate).
 rewrite (proj2 (Z.eqb_neq _ _) J). cbv zeta.
 destruct (Z.eqb_spec a 0x300) as [A|A].
 { rewrite A. rewrite (changed _ 0x807ff9bb A (read _ A (or_intror eq_refl))).
   change (PipelineZicsrMasks.prior old 0x300) with (word old 235490).
   unfold soft. cbn [Pos.eqb Z.eqb]. rewrite Z.land_0_r. intuition congruence. }
 destruct (Z.eqb_spec a 0x100) as [B|B].
 { rewrite B. rewrite (changed _ 0x800de133 B (read _ B (or_intror eq_refl))).
   change (PipelineZicsrMasks.prior old 0x100) with (Z.land (word old 235490) 0x800de133).
   unfold soft. cbn [Pos.eqb Z.eqb]. rewrite Z.land_0_r,<-Z.land_assoc,Z.land_diag. intuition congruence. }
 destruct (Z.eqb_spec a 0x304) as [C|C].
 { rewrite C. rewrite (changed _ 0xaaa C (read _ C (or_introl eq_refl))).
   change (PipelineZicsrMasks.prior old 0x304) with (word old 235486).
   unfold soft. cbn [Pos.eqb Z.eqb]. rewrite Z.land_0_r. intuition congruence. }
 destruct (Z.eqb_spec a 0x104) as [D|D].
 { rewrite D. rewrite (changed _ (Z.land (word old 235491) 0x222) D (read _ D (or_introl eq_refl))).
   change (PipelineZicsrMasks.prior old 0x104) with (Z.land (Z.land (word old 235486) 0x222) (word old 235491)).
   unfold soft. cbn [Pos.eqb Z.eqb]. rewrite Z.land_0_r.
   rewrite <-(Z.land_assoc (word old 235486) 0x222 (word old 235491)),(Z.land_comm 0x222 (word old 235491)),
     <-Z.land_assoc,Z.land_diag. intuition congruence. }
 tauto.
Qed.
Lemma retained:PipelineZicsrBuffered.retained old pins <-> idle pins old.
Proof.
 unfold PipelineZicsrBuffered.retained,idle,changes. rewrite F,pending. fold a.
 destruct (Z.eq_dec (stored a) 0) as [K|K].
 - rewrite <-(aliases K). assert (S0:PipelineZicsrBuffered.stable old) by (intro E;contradiction E;exact K).
   tauto.
 - rewrite (full K). destruct (no_other K) as (B&C&D&E&G&J).
   assert (X:PipelineZicsrBuffered.aliases old).
   { unfold PipelineZicsrBuffered.aliases. fold (address old) a. tauto. }
   unfold soft. rewrite (proj2 (Z.eqb_neq _ _) G),(proj2 (Z.eqb_neq _ _) J),Z.land_0_r. tauto.
Qed.
End Circuit.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis O:PipelineZicsrRetire.operation env s j.
Hypothesis Y:PipelineZicsrPermit.normal env s j.
Lemma reads:PipelineZicsrReads.idle env s j <-> idle (env j) old.
Proof.
 unfold PipelineZicsrReads.idle. fold old. destruct (flag old 57254) eqn:F.
 - pose proof (DutEdge.previous _ _ _ _ L) as P.
   destruct (Frame.at_edge _ _ _ _ P) as [d H].
   assert (V:IrqDeleg.valid old).
   { pose proof (CsrPathCommit.positive _ _ _ _ L (proj1 O)) as NZ.
     unfold old. destruct j;[contradiction|exact (IrqDeleg.reachable _ _ _ _ P)]. }
   exact (retained d old _ H V F (CsrNormalPort.edge _ _ _ _ P)).
 - unfold idle,external,changes. rewrite F. tauto.
Qed.
Definition result:=(if CsrPathRequest.write x then PipelineZicsrMasks.writes env s j else idle (env j) old) /\
 PipelineZicsrMasks.registers env s j.
Theorem exact:PipelineZicsrEndpoints.result env s j <-> result.
Proof.
 rewrite (PipelineZicsrMasks.exact _ _ _ _ L N O Y).
 unfold PipelineZicsrMasks.result,result. fold old i x. destruct (CsrPathRequest.write x);[reflexivity|].
 rewrite reads. reflexivity.
Qed.
End Step.

End PipelineZicsrIdle.
