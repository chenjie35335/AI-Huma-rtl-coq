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
Module PipelineZicsrMasks.
Import Bus CsrNormalBitMatch CsrPathReadFamily CsrPathReadBanks CsrPathHeld
 CsrPathTrapHeld CsrPathMachineHeld.
Local Open Scope Z_scope.
Definition wide old := (bitSlice (word old 235483) 30 32=?2).
Definition compression_off old := (bitSlice (word old 235483) 2 3=?0).
Definition hidden old a :=
 if a=?0x300 then 0xff81e615 else if a=?0x100 then 0x80000011 else
 if a=?0x301 then 0x3c000000 else if a=?0x305 then 2 else
 if a=?0x341 then 3 else if a=?0x141 then if compression_off old then 3 else 1 else 0.
Definition prior old a := CsrPathReadFamily.value_at old (PipelineZicsrRegisters.field a).
Definition visible old a := if wide old then prior old a=0
 else Z.land (prior old a) (hidden old a)=0.
Lemma at_one x y: Z.land x 2=Z.land y 2 <-> Z.testbit x 1=Z.testbit y 1.
Proof.
 split.
 - intro H. apply (f_equal (fun a=>Z.testbit a 1)) in H. cbn beta in H.
   rewrite !Z.land_spec in H. change (Z.testbit 2 1) with true in H. now rewrite !andb_true_r in H.
 - intro H. apply Z.bits_inj'. intros b B. rewrite !Z.land_spec.
   change 2 with (2^1). rewrite Z.pow2_bits_eqb by lia.
   destruct (Z.eqb_spec 1 b) as [<-|R];[now rewrite H|now rewrite !andb_false_r].
Qed.
Lemma low1 x: Z.land x 1=x mod 2.
Proof. exact (Z.land_ones x 1 ltac:(lia)). Qed.
Lemma low2 x: Z.land x 3=x mod 4.
Proof. exact (Z.land_ones x 2 ltac:(lia)). Qed.
Lemma normal old a:In a PipelineSeipKnownBus.addresses ->
 (PipelineZicsrReadState.normal old (PipelineZicsrRegisters.field a) <->
   Z.land (prior old a) (hidden old a)=0).
Proof.
 cbn [PipelineSeipKnownBus.addresses In].
 intro Rest. repeat destruct Rest as [<-|Rest];try contradiction.
 all: unfold hidden;cbn [Z.eqb Pos.eqb];try (rewrite Z.land_0_r;split;intro;[reflexivity|exact I]);try reflexivity.
 - change (Z.testbit (word old 235475) 1=false <-> Z.land (word old 235475) 2=Z.land 0 2).
   rewrite at_one. reflexivity.
 - rewrite low2. reflexivity.
 - change (word old 235476 mod (if compression_off old then 4 else 2)=0 <->
     Z.land (word old 235476) (if compression_off old then 3 else 1)=0).
   destruct (compression_off old);[rewrite low2|rewrite low1];reflexivity.
 - change (Z.land (word old 235490) 0x80000011=0 <->
     Z.land (Z.land (word old 235490) 0x800de133) 0x80000011=0).
   rewrite <- Z.land_assoc. reflexivity.
Qed.
Lemma visible_iff old a:In a PipelineSeipKnownBus.addresses ->
 PipelineZicsrBypass.pending (PipelineZicsrRegisters.field a)=false ->
 (PipelineZicsrReadState.visible old (PipelineZicsrRegisters.field a) <-> visible old a).
Proof.
 intros A R. unfold PipelineZicsrReadState.visible,visible,wide. rewrite R.
 destruct (bitSlice (word old 235483) 30 32=?2);[reflexivity|exact (normal old a A)].
Qed.
Definition covers q u m := Z.land (Z.land q m) u=Z.land q m.
Lemma covers_iff c q u m:0<=m<2^32 ->
 ((c=?2)||(c=?3)=true -> covers q u m) <->
 (forall b,0<=b<32 -> Z.testbit m b=true -> reads c b u=true -> Z.testbit q b=false).
Proof.
 intro M. unfold covers,reads. split.
 - intros H b B T R. apply andb_true_iff in R as [C V]. apply negb_true_iff in V.
   pose proof (f_equal (fun z=>Z.testbit z b) (H C)) as Q. cbn beta in Q.
   rewrite !Z.land_spec,T,V,andb_true_r,andb_false_r in Q. symmetry;exact Q.
 - intros H C. apply Z.bits_inj'. intros b B. rewrite !Z.land_spec.
   destruct (Z.testbit m b) eqn:J;[rewrite andb_true_r|now rewrite !andb_false_r,andb_false_l].
   destruct (Z.testbit u b) eqn:U;[apply andb_true_r|].
   assert (D:b<32).
   { destruct (Z_lt_ge_dec b 32);[lia|]. rewrite <-(Z.mod_small _ _ M),Z.mod_pow2_bits_high in J by lia. discriminate. }
   rewrite (H b ltac:(lia) J ltac:(rewrite C,U;reflexivity)). reflexivity.
Qed.
Definition preserve a:=
 if a=?0x305 then 2 else if a=?0x341 then 3 else if a=?0x141 then 1 else 0.
Definition writable a:=Z.ldiff (Z.ones 32) (preserve a).
Definition kept a y q:=
 if a=?0x301 then y=q else Z.land y (preserve a)=if a=?0x141 then 0 else Z.land q (preserve a).
Definition ordinary old a y q c u:=kept a y q /\
 (a=0x141 -> compression_off old=true -> reads c 1 u=true -> Z.testbit q 1=false).
Definition extended a y q c u:=kept a y q /\
 (a<>0x301 -> (c=?2)||(c=?3)=true -> covers q u (writable a)).
Lemma keep_iff old a y q c u:PipelineZicsrTail.group a=true ->
 (PipelineZicsrTail.normal old a y q c u <-> ordinary old a y q c u).
Proof.
 intro A. unfold PipelineZicsrTail.normal,ordinary,kept,preserve,compression_off.
 destruct (PipelineZicsrTail.class _ A) as [->|[->|[->| ->]]];cbn [Z.eqb Pos.eqb].
 - intuition discriminate.
 - rewrite at_one. intuition discriminate.
 - rewrite !low2. intuition discriminate.
 - rewrite low1. tauto.
Qed.
Lemma written a b:0<=b<32 -> Z.testbit (writable a) b=negb (Z.testbit (preserve a) b).
Proof. intro B. unfold writable. rewrite Z.ldiff_spec,Z.ones_spec_low by lia. reflexivity. Qed.
Lemma extended_iff a y q c u:PipelineZicsrTail.group a=true ->
 (PipelineZicsrTail.effect a y q c u <-> extended a y q c u).
Proof.
 intro A. unfold PipelineZicsrTail.effect,extended,kept.
 assert (B:0<=writable a<2^32).
 { destruct (PipelineZicsrTail.class _ A) as [->|[->|[->| ->]]];vm_compute;split;discriminate || reflexivity. }
 rewrite (covers_iff c q u _ B).
 assert (J:forall V:Prop,a<>0x301 -> ((a<>0x301 -> V) <-> V)) by tauto.
 destruct (PipelineZicsrTail.class _ A) as [->|[->|[->| ->]]];cbn [Z.eqb Pos.eqb].
 - intuition congruence.
 - rewrite J by discriminate. unfold preserve. cbn [Z.eqb Pos.eqb]. rewrite at_one.
   apply and_iff_compat_l. split;intros H b I D;apply H;[exact I| |exact I|].
   + rewrite written in D by lia. intro;subst. discriminate.
   + rewrite written by lia. change (negb (Z.testbit (2^1) b)=true).
     rewrite Z.pow2_bits_eqb,(proj2 (Z.eqb_neq 1 b) ltac:(lia)) by lia. reflexivity.
 - rewrite J by discriminate. unfold preserve,low. cbn [Z.eqb Pos.eqb]. rewrite !low2.
   apply and_iff_compat_l. split;intros H b I.
   + intro D. rewrite written in D by lia. change (negb (Z.testbit (Z.ones 2) b)=true) in D.
     apply H. destruct (Z_lt_ge_dec b 2);[rewrite Z.ones_spec_low in D by lia;discriminate|lia].
   + apply H;[lia|]. rewrite written by lia. change (negb (Z.testbit (Z.ones 2) b)=true).
     rewrite Z.ones_spec_high by lia. reflexivity.
 - rewrite J by discriminate. unfold preserve,low. cbn [Z.eqb Pos.eqb]. rewrite low1.
   apply and_iff_compat_l. split;intros H b I.
   + intro D. rewrite written in D by lia. change (negb (Z.testbit (Z.ones 1) b)=true) in D.
     apply H. destruct (Z_lt_ge_dec b 1);[rewrite Z.ones_spec_low in D by lia;discriminate|lia].
   + apply H;[lia|]. rewrite written by lia. change (negb (Z.testbit (Z.ones 1) b)=true).
     rewrite Z.ones_spec_high by lia. reflexivity.
Qed.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let rd:=bitSlice x 7 12.
Let a:=bitSlice x 20 32.
Let f:=PipelineZicsrRegisters.field a.
Let q:=prior old a.
Let c:=CsrNormalImmediate.command x.
Let u:=if 4<=?LoadHistory.funct3 x then CsrNormalImmediate.zimm x else CsrNormalPort.operand old.
Let y:=CsrNormalBitMatch.drive c u q.
Let m:=(a=?0x300).
Let z:=word old 235490.
Let stable:=Seip.stable (env j) old.
Definition registers:=rd<>0 ->
 if PipelineZicsrBypass.pending f then
    if flag (fst(s (Nat.pred j))) 236994 then PipelineZicsrTiming.restored_pins env s j else PipelineZicsrPulse.pins env s j
 else visible old a.
Definition tail:=if PipelineZicsrBefore.wide old x then extended a y q c u else ordinary old a y q c u.
Definition status:=if rd=?0 then
   if PipelineZicsrBefore.wide old x then PipelineZicsrStatusZero.valid m z (CsrNormalBitMatch.drive c u q) (CsrNormalBitMatch.drive c u 0)
   else PipelineZicsrBlind.normal env s j
  else PipelineZicsrStatusWrite.valid m z c u.
Definition delegated:=Z.land y 0xffff4400=Z.land q 0xffff4400 /\
  (wide old=true -> (c=?2)||(c=?3)=true -> covers q u 0xbbff).
Definition plain:=wide old=true -> c<>1 -> Z.land q u=q.
Definition writes:=
 if (a=?0x344)||(a=?0x144) then PipelineZicsrExtWrite.reduced env s j
 else stable /\ (if PipelineZicsrTail.group a then tail
 else if (a=?0x300)||(a=?0x100) then status
 else if a=?0x302 then delegated else plain).
Definition result:=(if CsrPathRequest.write x then writes else PipelineZicsrReads.idle env s j) /\ registers.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis O:PipelineZicsrRetire.operation env s j.
Hypothesis Y:PipelineZicsrPermit.normal env s j.
Let A:In a PipelineSeipKnownBus.addresses:=proj2 (proj2 (proj2 O)) Y.
Lemma direct:PipelineZicsrTiming.registers env s j <-> registers.
Proof.
 unfold PipelineZicsrTiming.registers,PipelineZicsrPlain.bypass,registers.
 fold old i x rd a f. destruct (Z.eqb_spec rd 0) as [B|B];[split;[intros _ R;contradiction|intros;exact I]|].
 rewrite orb_false_l. destruct (PipelineZicsrPlain.standard s j && PipelineZicsrPlain.readable a) eqn:R.
 - apply andb_true_iff in R as [M D]. destruct (PipelineZicsrPlain.read old _ D) as [P H].
   fold f in P,H. rewrite P. split;[intros _ _|intros;exact I]. unfold visible.
   unfold PipelineZicsrPlain.standard in M. fold old in M. apply negb_true_iff in M.
   unfold wide. rewrite M. exact (proj1 (normal _ _ A) H).
 - destruct (PipelineZicsrBypass.pending f) eqn:F;[tauto|]. unfold f. rewrite (visible_iff old a A F). tauto.
Qed.
Lemma endpoint:PipelineZicsrEndpoints.registers env s j <-> registers.
Proof.
 rewrite (PipelineZicsrReads.endpoint _ _ _ _ L N O Y),(PipelineZicsrPulse.direct _ _ _ _ L N O Y),
    (PipelineZicsrTiming.direct _ _ _ _ L N O Y). exact direct.
Qed.
Lemma vector (W:CsrPathRequest.write x=true) (G:PipelineZicsrTail.group a=true):
 PipelineZicsrEndpoints.result env s j <-> (stable /\ tail) /\ registers.
Proof.
 unfold PipelineZicsrEndpoints.result. rewrite endpoint,(PipelineZicsrTail.banks _ _ _ _ L N O Y W G).
 change ((stable /\ (if PipelineZicsrBefore.wide old x then PipelineZicsrTail.effect a y q c u
           else PipelineZicsrTail.normal old a y q c u)) /\ registers <-> (stable /\ tail) /\ registers).
 unfold tail. destruct (PipelineZicsrBefore.wide old x).
 - rewrite (extended_iff _ _ _ _ _ G). reflexivity.
 - rewrite (keep_iff _ _ _ _ _ _ G). reflexivity.
Qed.
Lemma delegation (W:CsrPathRequest.write x=true) (D:a=0x302):
 PipelineZicsrEndpoints.result env s j <-> (stable /\ delegated) /\ registers.
Proof.
 unfold PipelineZicsrEndpoints.result. rewrite endpoint,(PipelineZicsrDelegated.standard _ _ _ _ L N O Y W D).
 rewrite <-(PipelineZicsrDelegated.warl _ _ _ _ L N O Y W D).
 unfold PipelineZicsrDelegate.warl. rewrite (PipelineZicsrDelegated.write _ _ _ _ L N O Y W D).
 assert (Q:q=word old 235492) by (unfold q;rewrite D;reflexivity).
 unfold delegated,y,wide. rewrite Q,Z.eqb_eq.
 change ((Z.land (CsrNormalBitMatch.drive c u (word old 235492)) 0xffff4400=Z.land (word old 235492) 0xffff4400 /\ stable /\
  (bitSlice (word old 235483) 30 32=2 -> PipelineZicsrDelegated.covered c u (word old 235492))) /\ registers <-> 
   (stable /\ Z.land (CsrNormalBitMatch.drive c u (word old 235492)) 0xffff4400=Z.land (word old 235492) 0xffff4400 /\
   (bitSlice (word old 235483) 30 32=2 -> PipelineZicsrDelegated.covered c u (word old 235492))) /\ registers).
 tauto.
Qed.
Lemma simple (W:CsrPathRequest.write x=true) (R:PipelineZicsrPlain.readable a=true):
 PipelineZicsrWrites.plain env s j <-> (stable /\ plain) /\ registers.
Proof.
 destruct (PipelineZicsrPlain.read old a R) as [B H]. fold f in B.
 assert (P:registers <-> (rd<>0 -> wide old=true -> q=0)).
 { unfold registers. rewrite B. unfold visible. fold q. destruct (wide old).
   - tauto.
   - pose proof (proj1 (normal old a A) H). intuition discriminate. }
 pose proof (proj2 (PipelineZicsrExtWrite.commit _ _ _ _ L N O Y W)) as U.
 change (CsrNormalPort.operand old=u) in U.
 rewrite P. unfold plain,PipelineZicsrWrites.plain,PipelineZicsrPlainWrite.covers.
 fold old i x rd a f c stable. rewrite U.
 change (stable /\ (bitSlice (word old 235483) 30 32=2 -> if rd=?0 then (c<>1 -> Z.land q u=q) else q=0) <->
    (stable /\ (wide old=true -> c<>1 -> Z.land q u=q)) /\ (rd<>0 -> wide old=true -> q=0)).
 unfold wide. rewrite !Z.eqb_eq.
 destruct (Z.eqb_spec rd 0) as [D|D];[tauto|]. split.
 - intros [S0 T]. split;[split;[exact S0|intros K _;rewrite (T K),Z.land_0_l;reflexivity]|tauto].
 - tauto.
Qed.
Lemma status_iff (G:(a=?0x300)||(a=?0x100)=true):
 PipelineZicsrWrites.status env s j <-> (stable /\ status) /\ registers.
Proof.
 assert (Q:q=(if m then z else Z.land z 0x800de133)).
 { unfold q,m. apply orb_true_iff in G as [G|G];apply Z.eqb_eq in G;rewrite G;reflexivity. }
 assert (P:PipelineZicsrBypass.pending f=false).
 { unfold f. apply orb_true_iff in G as [G|G];apply Z.eqb_eq in G;rewrite G;reflexivity. }
 unfold PipelineZicsrWrites.status,status,registers. fold old i x rd a f m z u c stable.
 rewrite Q,P. destruct (Z.eqb_spec rd 0) as [D|D];[tauto|].
 unfold f. rewrite (visible_iff old a A P). tauto.
Qed.
Theorem exact:PipelineZicsrEndpoints.result env s j <-> result.
Proof.
 pose proof (PipelineZicsrTiming.exact _ _ _ _ L N O Y) as X.
 unfold PipelineZicsrTiming.result in X. unfold result. fold old i x a rd in X.
 destruct (CsrPathRequest.write x) eqn:W;[|rewrite X,direct;reflexivity].
 unfold writes. destruct (PipelineZicsrTail.group a) eqn:G.
 - assert (P:(a=?0x344)||(a=?0x144)=false).
   { destruct (PipelineZicsrTail.class _ G) as [D|[D|[D|D]]];rewrite D;reflexivity. }
   rewrite P. exact (vector W G).
 - destruct ((a=?0x300)||(a=?0x100)) eqn:M.
   + assert (P:(a=?0x344)||(a=?0x144)=false).
     { apply orb_true_iff in M as [M|M];apply Z.eqb_eq in M;rewrite M;reflexivity. }
     rewrite P,X. exact (status_iff M).
   + destruct ((a=?0x344)||(a=?0x144)) eqn:P;[rewrite X,direct;reflexivity|].
     destruct (a=?0x302) eqn:D;[exact (delegation W (proj1 (Z.eqb_eq _ _) D))|]. apply Z.eqb_neq in D.
     rewrite X. apply (simple W).
     pose proof A as R. cbn [PipelineSeipKnownBus.addresses In] in R.
     unfold PipelineZicsrTail.group in G.
     rewrite !orb_false_iff,!Z.eqb_neq in G,M,P.
     repeat destruct R as [R|R];try contradiction;try (rewrite <-R;reflexivity);lia.
Qed.
End Step.

End PipelineZicsrMasks.
