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
Module PipelineZicsrDelegated.
Import CsrNormalPort CsrNormalBitMatch Bus.
Definition reserved c u q:=
 let r:=Z.land u 0xffff4400 in
 if c=?2 then Z.land r q=r else if c=?3 then Z.land r q=0
 else r=Z.land q 0xffff4400.
Definition covered c u q:=
 (c=?2)||(c=?3)=true -> Z.land (Z.land q 0xbbff) u=Z.land q 0xbbff.
Lemma reserved_exact c u q:
 Z.land (drive c u q) 0xffff4400=Z.land q 0xffff4400 <-> reserved c u q.
Proof.
 unfold reserved,drive. destruct (c=?2).
 - split;intro X;apply Z.bits_inj';intros n N;apply (f_equal (fun a=>Z.testbit a n)) in X;
    cbn beta in X;rewrite !Z.land_spec,?Z.lor_spec in X;rewrite !Z.land_spec,?Z.lor_spec;
    destruct (Z.testbit q n),(Z.testbit u n),(Z.testbit 0xffff4400 n);reflexivity || discriminate.
 - destruct (c=?3);[|reflexivity].
   split;intro X;apply Z.bits_inj';intros n N;apply (f_equal (fun a=>Z.testbit a n)) in X;
   cbn beta in X;rewrite !Z.land_spec,?Z.bits_0 in X;rewrite !Z.land_spec,?Z.bits_0;
   destruct (Z_lt_ge_dec n 32).
   all: try (assert (Y:Z.testbit 0xffff4400 n=false)
     by (change (Z.testbit (0xffff4400 mod 2^32) n=false);rewrite Z.mod_pow2_bits_high by lia;reflexivity);
      rewrite Y;rewrite !andb_false_r,?andb_false_l;reflexivity).
   all: try rewrite HumaCsrChecker.inv_bit in X by lia;try rewrite HumaCsrChecker.inv_bit by lia;
    destruct (Z.testbit q n),(Z.testbit u n),(Z.testbit 0xffff4400 n);reflexivity || discriminate.
Qed.
Lemma cover_exact c u q:
 Z.land (drive c u q) 0xbbff=Z.land (drive c u 0) 0xbbff <-> covered c u q.
Proof.
 split.
 - intros X C. apply Z.bits_inj'. intros n N. rewrite !Z.land_spec.
   destruct (Z_lt_ge_dec n 32).
   + pose proof (f_equal (fun a=>Z.testbit a n) X) as R. cbn beta in R.
     rewrite !Z.land_spec in R. destruct (Z.testbit 0xbbff n);[|now rewrite andb_false_r].
     rewrite !andb_true_r in R. rewrite !andb_true_r.
     pose proof (proj1 (CsrNormalBitMatch.visible _ n _ _ _ ltac:(lia)) R) as V.
     unfold reads in V. rewrite C in V. destruct (Z.testbit u n);[now rewrite andb_true_r|].
     rewrite (V eq_refl),Z.bits_0. reflexivity.
   + assert (Y:Z.testbit 0xbbff n=false) by
       (change (Z.testbit (0xbbff mod 2^32) n=false);rewrite Z.mod_pow2_bits_high by lia;reflexivity).
     now rewrite Y,andb_false_r.
 - intro C. apply Z.bits_inj'. intros n N. rewrite !Z.land_spec.
   destruct (Z_lt_ge_dec n 32).
   + destruct (Z.testbit 0xbbff n) eqn:B;[|now rewrite !andb_false_r].
     rewrite !andb_true_r. apply (proj2 (CsrNormalBitMatch.visible _ n _ _ _ ltac:(lia))).
     intro R. apply andb_true_iff in R as [G V]. apply negb_true_iff in V.
     specialize (C G). apply (f_equal (fun a=>Z.testbit a n)) in C. cbn beta in C.
     rewrite !Z.land_spec,B,V,!andb_true_r,andb_false_r in C. now rewrite <-C,Z.bits_0.
   + assert (Y:Z.testbit 0xbbff n=false) by
       (change (Z.testbit (0xbbff mod 2^32) n=false);rewrite Z.mod_pow2_bits_high by lia;reflexivity).
     now rewrite Y,!andb_false_r.
Qed.
Lemma wide x y q:0<=x<2^32 ->
 (x=Z.lor (Z.land q 0xffff4400) (Z.land y 0xbbff) <->
   Z.land x 0xffff4400=Z.land q 0xffff4400 /\ Z.land x 0xbbff=Z.land y 0xbbff).
Proof.
 intro B. split.
 - intro E. rewrite E,!Z.land_lor_distr_l,<- !Z.land_assoc.
   change (Z.lor (Z.land q 0xffff4400) (Z.land y 0)=Z.land q 0xffff4400 /\
           Z.lor (Z.land q 0) (Z.land y 0xbbff)=Z.land y 0xbbff).
   now rewrite !Z.land_0_r,Z.lor_0_l,Z.lor_0_r.
 - intros [R P]. rewrite <-R,<-P,<-Z.land_lor_distr_r. change (x=Z.land x (Z.ones 32)).
   now rewrite Z.land_ones,(Z.mod_small _ _ B) by lia.
Qed.
Lemma adjusted pins old:0<=word old 323818<2^32 ->
 (PipelineZicsrRetire.adjusted pins old 0x302 <->
  PipelineZicsrDelegate.warl old /\
  Z.land (word old 323818) 0xbbff=Z.land (PipelineZicsrRaw.result old) 0xbbff /\ Seip.stable pins old).
Proof.
 intro B. unfold PipelineZicsrRetire.adjusted,PipelineZicsrWideBank.agrees,PipelineZicsrWideBank.same,
   PipelineWideMasks.ok37,PipelineWideMasks.ok33,PipelineWideMasks.ok38.
 rewrite (wide _ _ _ B). cbn [Z.eqb Pos.eqb]. split.
 - intros ((_&_&_&_&D&_)&_&_&_&_&S0). exact (conj (proj1 (D eq_refl)) (conj (proj2 (D eq_refl)) S0)).
 - intros (R&P&S0). split.
   + refine (conj _ (conj _ (conj _ (conj _ (conj (fun _=>conj R P) _)))));intuition discriminate.
   + split;[intros f E;destruct f;discriminate|]. refine (conj _ (conj _ (conj _ S0)));intuition discriminate.
Qed.
Lemma ordinary pins old: PipelineZicsrSpecialWrite.ordinary old pins 0x302 <->
  PipelineZicsrDelegate.warl old /\ Seip.stable pins old.
Proof.
 unfold PipelineZicsrSpecialWrite.ordinary,PipelineZicsrSide.kept,PipelineZicsrBefore.masks,
   PipelineZicsrBefore.matches. intuition congruence.
Qed.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let a:=bitSlice x 20 32.
Let q:=word old 235492.
Let c:=CsrNormalImmediate.command x.
Let rd:=bitSlice x 7 12.
Let imm:=(4<=?LoadHistory.funct3 x).
Let mask:=if imm then CsrNormalImmediate.zimm x else operand old.
Let mxl:=bitSlice (word old 235483) 30 32.
Definition strip:=CsrPathRequest.write x && (a=?0x302).
Definition allowed:=if imm then (c=1 -> Z.land q 0xffff4400=0)
    else reserved c (operand old) q.
Definition reduced:=Seip.stable (env j) old /\ allowed /\
  (mxl=2 -> if rd=?0 then covered c mask q else q=0).
Definition result:=if strip then reduced else PipelineZicsrLowWrite.result env s j.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis O:PipelineZicsrRetire.operation env s j.
Hypothesis Y:PipelineZicsrPermit.normal env s j.
Hypothesis W:CsrPathRequest.write x=true.
Hypothesis A:a=0x302.
Lemma issued:operand old=mask.
Proof.
 destruct O as (E&T&K&Rest).
 pose proof (proj2 (PipelineZicsrPermit.arbitration _ _ _ _ L E N T K) Y) as Arb.
 pose proof (Rest Y) as R.
 destruct (PipelineZicsrRaw.both _ _ _ _ L E N T Arb K R W a) as [V B]. fold old st i x a in V,B.
 rewrite Z.eqb_refl in V,B.
 pose proof (proj1 (PipelineZicsrRaw.linked _ _ _ _ L E N T K R W)) as Link.
 pose (M:=fun _:CsrIrq.taken old=false => proj1 (PipelineWidth.instruction _ _ _ _ L N E)).
 pose proof (CsrPathSource.correspondence _ _ _ _ L E Arb M _ B V Link) as Q.
 pose proof (StoreRetirement.active _ _ _ _ L E) as Act.
 destruct (CsrPathZicsr.operands _ _ _ _ L Act Arb M Q _ B V) as [_ F].
 pose proof (proj2 (CsrNormalImmediate.trace _ _ _ _ _ L Act V)) as U.
 rewrite (PipelineStoreMasks.raw _ _ _ _ L E N) in U. unfold CsrNormalImmediate.source in U. fold i x imm in U. fold old in F. unfold mask. destruct imm;[exact (eq_trans F U)|reflexivity].
Qed.

Lemma write:word old 323818=drive c mask q.
Proof.
 pose proof (CsrNormalPort.edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as D.
 change (word old 323818=drive (ctrl old) (operand old) (read_csr old)) in D.
 pose proof (PipelineZicsrPlainWrite.command _ _ _ _ L N O Y W) as C. fold old i x c in C.
 assert (S0:PipelineZicsrSpecialWrite.special a=true) by (rewrite A;reflexivity).
 pose proof (PipelineZicsrSpecialWrite.physical _ _ _ _ L N O Y W S0) as R. fold old i x a in R. rewrite A in R.
 rewrite C,R,issued in D. exact D.
Qed.
Lemma warl:PipelineZicsrDelegate.warl old <-> allowed.
Proof.
 unfold PipelineZicsrDelegate.warl. fold q. rewrite write,reserved_exact. unfold allowed,mask.
 destruct imm;[|reflexivity].
 unfold reserved. assert (Z0:Z.land (CsrNormalImmediate.zimm x) 0xffff4400=0).
 { assert (B:0<=CsrNormalImmediate.zimm x<2^5) by exact (bitSlice_bounds 15 20 x).
   rewrite <-(Z.mod_small _ _ B),<-Z.land_ones,<-Z.land_assoc by lia.
   change (Z.land (CsrNormalImmediate.zimm x) 0=0). apply Z.land_0_r. }
 rewrite Z0,Z.land_0_l. destruct O as (_&_&K&_).
 pose proof (proj2 (CsrNormalImmediate.instruction _ (proj1 (CsrPathRequest.code _) K))) as Kind.
 unfold c,CsrNormalImmediate.command. fold i x in Kind.
 destruct Kind as [G|[G|[G|[G|[G|[G|[]]]]]]];rewrite <-G;
   change (bitSlice _ 0 2) with 1 || change (bitSlice _ 0 2) with 2 || change (bitSlice _ 0 2) with 3.
 all: cbn [Z.eqb Pos.eqb];intuition congruence.
Qed.
Lemma standard:PipelineZicsrPlain.bank env s j <->
 allowed /\ Seip.stable (env j) old /\ (mxl=2 -> covered c mask q).
Proof.
 rewrite <-PipelineZicsrPlain.bank_exact.
 unfold PipelineZicsrBefore.injection. fold old i x a.
 rewrite W,A. destruct (PipelineZicsrBefore.wide old x) eqn:B.
 - destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
   pose proof (proj1 (PhysicalPc.get d old H 323818 32 198 9 ltac:(vm_compute;auto))) as R.
   rewrite (adjusted _ _ R),warl. unfold PipelineZicsrRaw.result.
   pose proof (PipelineZicsrPlainWrite.command _ _ _ _ L N O Y W) as C. fold old i x c in C.
   rewrite write,C,issued,cover_exact. apply andb_true_iff in B as [B _]. apply Z.eqb_eq in B. fold mxl in B. tauto.
 - assert (P:PipelineZicsrRetire.pending x=false).
   { unfold PipelineZicsrRetire.pending. fold a. rewrite A. reflexivity. }
   rewrite P. 
   change (PipelineZicsrSpecialWrite.ordinary old (env j) 0x302 <-> allowed /\ Seip.stable (env j) old /\ (mxl=2 -> covered c mask q)).
   rewrite ordinary,warl. assert (U:mxl=2 -> covered c mask q).
   { intro R. unfold PipelineZicsrBefore.wide in B. fold mxl c in B. rewrite R,Z.eqb_refl,andb_true_l in B.
     apply negb_false_iff in B. apply Z.eqb_eq in B. unfold covered. rewrite B. discriminate. }
   tauto.
Qed.
Lemma registers:PipelineZicsrEndpoints.registers env s j <-> (rd<>0 -> mxl=2 -> q=0).
Proof.
 unfold PipelineZicsrEndpoints.registers,PipelineZicsrPlain.bypass,PipelineZicsrPlain.standard,
   PipelineZicsrReadState.visible. fold old i x a rd mxl.
 rewrite A. change ((if (rd=?0) || (negb (mxl=?2) && true) then True else
    if mxl=?2 then q=0 else True) <-> (rd<>0 -> mxl=2 -> q=0)).
 destruct (Z.eqb_spec rd 0),(Z.eqb_spec mxl 2);cbn [negb orb andb];intuition congruence.
Qed.
Lemma effect:PipelineZicsrEndpoints.result env s j <-> reduced.
Proof.
 unfold PipelineZicsrEndpoints.result,reduced. rewrite standard,registers.
 destruct (Z.eqb_spec rd 0) as [D|D];[tauto|].
 assert (U:q=0 -> covered c mask q).
 { unfold covered. intros H _. rewrite H,!Z.land_0_l. reflexivity. }
 tauto.
Qed.
End Step.
Theorem exact init env s j (L:DutTrace.legal init env s (S j)) (N:StqFastTypeQNoA.rv32im s j)
 (O:PipelineZicsrRetire.operation env s j) (Y:PipelineZicsrPermit.normal env s j):
 PipelineZicsrEndpoints.result env s j <-> result env s j.
Proof.
 unfold result. destruct (strip env s j) eqn:B;[|exact (PipelineZicsrLowWrite.exact _ _ _ _ L N O Y)].
 unfold strip in B. apply andb_true_iff in B as [W A]. apply Z.eqb_eq in A.
 exact (effect _ _ _ _ L N O Y W A).
Qed.
End PipelineZicsrDelegated.
