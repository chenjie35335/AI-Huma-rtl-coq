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
Module PipelineZicsrTail.
Import CsrNormalPort CsrNormalBitMatch Bus.
Definition group a:=(a=?0x301)||(a=?0x305)||(a=?0x341)||(a=?0x141).
Lemma class a:group a=true -> a=0x301 \/ a=0x305 \/ a=0x341 \/ a=0x141.
Proof. unfold group. rewrite !orb_true_iff,!Z.eqb_eq. tauto. Qed.
Definition normal old a y q c u:=
 if a=?0x301 then y=q else if a=?0x305 then Z.testbit y 1=Z.testbit q 1
 else if a=?0x341 then y mod 4=q mod 4
 else y mod 2=0 /\ ((bitSlice (word old 235483) 2 3=?0)=true -> reads c 1 u=true -> Z.testbit q 1=false).
Definition effect a y q c u:=
 if a=?0x301 then y=q else if a=?0x305 then Z.testbit y 1=Z.testbit q 1 /\
 (forall b,0<=b<32 -> b<>1 -> reads c b u=true -> Z.testbit q b=false)
 else (if a=?0x341 then y mod 4=q mod 4 else y mod 2=0) /\
 (forall b,low a<=b<32 -> reads c b u=true -> Z.testbit q b=false).
Lemma wide_vector q c u:0<=drive c u q<2^32 ->
 (drive c u q=PipelineZicsrVector.masked q (drive c u 0) <->
 Z.testbit (drive c u q) 1=Z.testbit q 1 /\
 (forall b,0<=b<32 -> b<>1 -> reads c b u=true -> Z.testbit q b=false)).
Proof.
 intro Q. split.
 - intro R. split.
   + rewrite R,PipelineZicsrVector.pick by lia. reflexivity.
   + intros b B N. pose proof (f_equal (fun t=>Z.testbit t b) R) as F. cbn beta in F.
     rewrite PipelineZicsrVector.pick,(proj2 (Z.eqb_neq _ _) N) in F by lia.
     exact (proj1 (PipelineZicsrExtWrite.visible _ _ _ b B) F).
 - intros [A H]. apply StatusBits.bounded;[exact Q| |].
   + unfold PipelineZicsrVector.masked.
     apply (HumaStoreChecker.bitwise_bounded Z.lor orb _ _ 32 Z.lor_spec eq_refl ltac:(lia));
       apply (StatusBits.bound _ _ 30 2);lia.
   + intros n B. rewrite PipelineZicsrVector.pick by lia.
     destruct (Z.eqb_spec (Z.of_nat n) 1) as [Y|Y];[now rewrite Y|].
     exact (proj2 (PipelineZicsrExtWrite.visible c u q (Z.of_nat n) ltac:(lia)) (H (Z.of_nat n) ltac:(lia) Y)).
Qed.
Lemma regular old a pins:group a=true ->
 (read_csr old=CsrPathReadFamily.value_at old (PipelineZicsrRegisters.field a)) ->
 word old 323818=CsrNormalPort.result old ->
 (PipelineZicsrSpecialWrite.ordinary old pins a <-> Seip.stable pins old /\
  normal old a (CsrNormalPort.result old) (read_csr old) (ctrl old) (operand old)).
Proof.
 intros G D U. unfold PipelineZicsrSpecialWrite.ordinary,PipelineZicsrSide.kept,PipelineZicsrBefore.masks,
   PipelineZicsrBefore.matches,normal. rewrite U.
 destruct (class a G) as [B|[B|[B|B]]];subst a;cbn [Z.eqb Pos.eqb].
 - change (read_csr old=word old 235483) in D. rewrite <-D. intuition congruence.
 - change (read_csr old=word old 235475) in D. rewrite <-D. intuition congruence.
 - intuition congruence.
 - intuition congruence.
Qed.
Lemma adjusted old pins a:group a=true ->
 (read_csr old=CsrPathReadFamily.value_at old (PipelineZicsrRegisters.field a)) ->
 word old 323818=CsrNormalPort.result old -> 0<=word old 323818<2^32 ->
 (PipelineZicsrWideTrap.matches old a <-> PipelineZicsrWideTrap.bits old a) ->
 (PipelineZicsrRetire.adjusted pins old a <-> Seip.stable pins old /\
  effect a (CsrNormalPort.result old) (read_csr old) (ctrl old) (operand old)).
Proof.
 intros G D U B V. unfold PipelineZicsrRetire.adjusted. rewrite V.
 unfold PipelineZicsrWideBank.agrees,PipelineZicsrWideBank.same,PipelineWideMasks.ok37.
 rewrite (proj2 (Z.eqb_neq a 0x344) ltac:(pose proof (class _ G);lia)).
 assert (A:PipelineWideMasks.ok33 old a /\ PipelineWideMasks.ok38 old a).
 { unfold PipelineWideMasks.ok33,PipelineWideMasks.ok38. pose proof (class _ G);intuition congruence. }
 assert (N:a<>0xf14 /\ a<>0x340 /\ a<>0x105 /\ a<>0x140 /\ a<>0x180 /\ a<>0x302 /\ a<>0x303 /\ a<>0x144)
 by (pose proof (class _ G);lia).
 assert (R:(word old 323818=PipelineZicsrVector.masked (read_csr old) (PipelineZicsrRaw.result old) <->
  Z.testbit (CsrNormalPort.result old) 1=Z.testbit (read_csr old) 1 /\
  (forall b,0<=b<32 -> b<>1 -> reads (ctrl old) b (operand old)=true -> Z.testbit (read_csr old) b=false))).
 { rewrite U in B |- *. exact (wide_vector _ _ _ B). }
 unfold effect. split.
 - intros ((M&_&_&P&_&_)&T&_&_&_&S0). split;[exact S0|].
   destruct (class a G) as [J|[J|[J|J]]];subst a;cbn [Z.eqb Pos.eqb].
   + change (read_csr old=word old 235483) in D. rewrite D,<-U. apply M;reflexivity.
   + change (read_csr old=word old 235475) in D. apply R. rewrite D. apply P;reflexivity.
   + change (read_csr old=word old 235484) in D. rewrite D,<-U. exact (T CsrPathTrapHeld.MEPC eq_refl).
   + change (read_csr old=word old 235476) in D. rewrite D,<-U. exact (T CsrPathTrapHeld.SEPC eq_refl).
 - intros [S0 T]. refine (conj _ (conj _ (conj (proj1 A) (conj (proj2 A) (conj _ S0))))).
   + refine (conj _ (conj _ (conj _ (conj _ (conj _ _)))));try tauto.
     * intro J. subst a. change (read_csr old=word old 235483) in D. rewrite U,<-D. exact T.
     * intro J. subst a. change (read_csr old=word old 235475) in D. rewrite <-D. apply R. exact T.
   + intros f H. destruct f;cbn [CsrPathTrapHeld.bank BankPins.addr CsrNormalPins.csr39 CsrNormalPins.csr40
      CsrNormalPins.csr41 CsrNormalPins.csr45 CsrNormalPins.csr47 CsrNormalPins.csr48] in H;subst a;try discriminate G.
     * change (read_csr old=word old 235484) in D. rewrite D,<-U in T. exact T.
     * change (read_csr old=word old 235476) in D. rewrite D,<-U in T. exact T.
   + tauto.
Qed.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let a:=bitSlice x 20 32.
Let f:=PipelineZicsrRegisters.field a.
Let c:=CsrNormalImmediate.command x.
Let u:=if 4<=?LoadHistory.funct3 x then CsrNormalImmediate.zimm x else operand old.
Let q:=CsrPathReadFamily.value_at old f.
Let y:=drive c u q.
Definition strip:=CsrPathRequest.write x && group a && ((a=?0x301)||(bitSlice x 7 12=?0)).
Definition unchanged:=(bitSlice x 7 12<>0 -> bitSlice q 30 32<>2 /\ Z.land q 0x3c000000=0).
Definition reduced:=Seip.stable (env j) old /\ unchanged /\
 (if PipelineZicsrBefore.wide old x then effect a y q c u else normal old a y q c u).
Definition result:=if strip then reduced else PipelineZicsrBlind.result env s j.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis O:PipelineZicsrRetire.operation env s j.
Hypothesis Y:PipelineZicsrPermit.normal env s j.
Hypothesis W:CsrPathRequest.write x=true.
Hypothesis A:group a=true.
Lemma special:PipelineZicsrSpecialWrite.special a=true.
Proof. destruct (class a A) as [->|[->|[->| ->]]];reflexivity. Qed.
Lemma registers:a=0x301 \/ bitSlice x 7 12=0 ->
 (PipelineZicsrEndpoints.registers env s j <-> unchanged).
Proof.
 intros J. unfold unchanged.
 destruct (Z.eq_dec (bitSlice x 7 12) 0) as [Z|Z].
 - split;[intros _ H;contradiction|]. intro.
   unfold PipelineZicsrEndpoints.registers,PipelineZicsrPlain.bypass. fold old i x. rewrite Z. exact I.
 - destruct J as [J|J];[|contradiction].
   rewrite (PipelineZicsrSpecialWrite.visible _ _ _ _ L N O Y special Z).
   fold old i x a f. unfold q,f. rewrite J.
   change ((if bitSlice (word old 235483) 30 32=?2 then word old 235483=0 else Z.land (word old 235483) 0x3c000000=0) <->
     (bitSlice x 7 12<>0 -> bitSlice (word old 235483) 30 32<>2 /\ Z.land (word old 235483) 0x3c000000=0)).
   destruct (Z.eqb_spec (bitSlice (word old 235483) 30 32) 2) as [B|B];[|tauto].
   split;[intro R;rewrite R in B;discriminate|intro R;exfalso;exact (proj1 (R Z) B)].
Qed.
Lemma banks:PipelineZicsrPlain.bank env s j <->
 Seip.stable (env j) old /\
 (if PipelineZicsrBefore.wide old x then effect a y q c u else normal old a y q c u).
Proof.
 pose proof (PipelineZicsrSpecialWrite.physical _ _ _ _ L N O Y W special) as Q. fold old i x a f q in Q.
 pose proof (CsrNormalPort.edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as R. fold old in R.
 destruct (PipelineZicsrExtWrite.commit _ _ _ _ L N O Y W) as [C U]. change (ctrl old=c) in C. change (operand old=u) in U.
 assert (J:CsrNormalPort.result old=y).
 { change (drive (ctrl old) (operand old) (read_csr old)=y). now rewrite C,U,Q. }
 rewrite <-PipelineZicsrPlain.bank_exact. unfold PipelineZicsrBefore.injection. fold old i x a.
 rewrite W. destruct (PipelineZicsrBefore.wide old x) eqn:B.
 - pose proof O as (E&T&K&Rest). pose proof (proj2 (PipelineZicsrPermit.arbitration _ _ _ _ L E N T K) Y) as Arb.
   assert (Wide:bitSlice (word st 232775) 30 32=2).
   { pose proof (proj1 (PipelineZicsrReadState.capture _ _ _ _ L)) as V. fold old st in V.
     rewrite V. exact (proj1 (Z.eqb_eq _ _) (proj1 (andb_prop _ _ B))). }
   destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
   rewrite (adjusted old (env j) a A Q R (proj1 (PhysicalPc.get d old H 323818 32 198 9 ltac:(vm_compute;auto)))
     (PipelineZicsrWideTrap.detail _ _ _ _ L E N T Arb K (Rest Y) W Wide)).
   rewrite J,Q,C,U. reflexivity.
 - assert (P:PipelineZicsrRetire.pending x=false).
   { unfold PipelineZicsrRetire.pending. fold a. destruct (class a A) as [->|[->|[->| ->]]];reflexivity. }
   rewrite P. rewrite <-J,<-Q,<-C,<-U. exact (regular old a (env j) A Q R).
Qed.
End Step.
Theorem exact init env s j (L:DutTrace.legal init env s (S j)) (N:StqFastTypeQNoA.rv32im s j)
 (O:PipelineZicsrRetire.operation env s j) (Y:PipelineZicsrPermit.normal env s j):
 PipelineZicsrEndpoints.result env s j <-> result env s j.
Proof.
 unfold result. destruct (strip env s j) eqn:B;[|exact (PipelineZicsrBlind.exact _ _ _ _ L N O Y)].
 unfold strip in B. rewrite !andb_true_iff,orb_true_iff,!Z.eqb_eq in B.
 destruct B as [[W A] Z]. unfold PipelineZicsrEndpoints.result,reduced.
 rewrite (banks _ _ _ _ L N O Y W A),(registers _ _ _ _ L N O Y A Z). tauto.
Qed.
End PipelineZicsrTail.
