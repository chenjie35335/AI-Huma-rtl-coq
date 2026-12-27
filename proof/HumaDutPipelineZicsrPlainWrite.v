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
Module PipelineZicsrPlainWrite.
Import PipelineZicsrPlain CsrNormalBitMatch CsrNormalPort.
Definition covers old v:=Z.land v (operand old)=v.
Lemma masked m x v z:Z.land v z=v ->
 Z.land (drive m x v) z=Z.land (drive m x 0) z ->
 drive m x v=drive m x 0.
Proof.
 intros R H. apply Z.bits_inj. intro n.
 apply (f_equal (fun a=>Z.testbit a n)) in H,R. cbn beta in H,R.
 rewrite !Z.land_spec in H. rewrite Z.land_spec in R. destruct (Z.testbit z n).
 - rewrite !andb_true_r in H;exact H.
 - rewrite andb_false_r in R. symmetry in R. unfold drive.
   destruct (m=?2),(m=?3);rewrite ?Z.lor_spec,?Z.land_spec,?Z.bits_0,?R;reflexivity.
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
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis O:PipelineZicsrRetire.operation env s j.
Hypothesis Y:PipelineZicsrPermit.normal env s j.
Hypothesis W:CsrPathRequest.write x=true.
Hypothesis A:plain a=true.
Let P:=DutEdge.previous _ _ _ _ L.
Lemma read_value:read_csr old=v.
Proof.
 destruct O as (E&T&K&Rest).
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 exact (PipelineZicsrNarrow.observed_value d old a H A
   (proj2 (PipelineZicsrRaw.linked _ _ _ _ L E N T K (Rest Y) W))).
Qed.
Lemma no_hart:a<>0xf14.
Proof.
 destruct Y as [_ [_ U]]. unfold PipelineZicsrPermit.access,CsrPathPermit.deny in U.
 fold old i x a in U. intro R. rewrite R,W in U. rewrite !orb_false_iff in U. intuition discriminate.
Qed.
Lemma consequence:PipelineZicsrRetire.adjusted (env j) old a ->
 word old 323818=PipelineZicsrRaw.result old.
Proof.
 intros (S0&D&_&M&_). destruct S0 as (_&_&U&_&_&J).
 assert (B: a=0x340 \/ a=0x105 \/ a=0x140 \/ a=0x180 \/ a=0x303 \/ a=0x304 \/ a=0x104 \/
   a=0x342 \/ a=0x343 \/ a=0x142 \/ a=0x143).
 { pose proof no_hart. pose proof A as R. unfold plain in R. apply existsb_exists in R as (b&I&V).
   apply Z.eqb_eq in V. cbn [In] in I. lia. }
 destruct B as [B|[B|[B|[B|B]]]];try (apply U;tauto).
 destruct B as [B|[B|[B|[B|[B|[B|B]]]]]].
 4-7: rewrite B in D.
 4: exact (D CsrPathTrapHeld.MCause eq_refl).
 4: exact (D CsrPathTrapHeld.MTVal eq_refl).
 4: exact (D CsrPathTrapHeld.SCause eq_refl).
 4: exact (D CsrPathTrapHeld.STVal eq_refl).
 all: pose proof (CsrNormalPort.edge _ _ _ _ P) as R;fold old in R;
      change (word old 323818=drive (ctrl old) (operand old) (read_csr old)) in R;
      rewrite read_value in R;rewrite R;unfold v,f;rewrite B.
 - specialize (J B). rewrite R in J. unfold v,f in J. rewrite B in J.
   apply (masked _ _ _ 0x222);[|exact J].
   pose proof (CsrPathCommit.positive _ _ _ _ L (proj1 O)) as H.
   destruct j;[contradiction|exact (IrqDeleg.reachable _ _ _ _ P)].
 - specialize (M (or_introl B)). rewrite R in M. unfold v,f in M. rewrite B in M.
   apply (masked _ _ _ 0xaaa);[|exact M].
   exact (CsrPathMachineMask.clean _ _ _ _ CsrPathMachineHeld.MIE P (CsrPathCommit.positive _ _ _ _ L (proj1 O)) I).
 - specialize (M (or_intror B)). rewrite R in M. unfold v,f in M. rewrite B in M.
   apply (masked _ _ _ (Z.land (word old 235491) 0x222));[|exact M].
   change (Z.land (Z.land (Z.land (word old 235486) 0x222) (word old 235491)) (Z.land (word old 235491) 0x222)=
     Z.land (Z.land (word old 235486) 0x222) (word old 235491)).
   apply Z.bits_inj;intro n. rewrite !Z.land_spec.
   destruct (Z.testbit (word old 235486) n),(Z.testbit 0x222 n),(Z.testbit (word old 235491) n);reflexivity.
Qed.
Lemma command:ctrl old=CsrNormalImmediate.command x.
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
 destruct (CsrPathZicsr.operands _ _ _ _ L Act Arb M Q _ B V) as [F _].
 pose proof (proj1 (CsrNormalImmediate.trace _ _ _ _ _ L Act V)) as U.
 rewrite (PipelineStoreMasks.raw _ _ _ _ L E N) in U. exact (eq_trans F U).
Qed.
Lemma wide_match: PipelineZicsrBefore.wide old x=true ->
 (word old 323818=PipelineZicsrRaw.result old <-> covers old v).
Proof.
 intro B. apply andb_true_iff in B as [Wide Not1].
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 assert (Bound:0<=v<2^32).
 { rewrite <-read_value. exact (proj1 (PhysicalPc.get _ _ H 57253 32 195 276 ltac:(vm_compute;auto))). }
 pose proof (CsrNormalPort.edge _ _ _ _ P) as R.
 change (word old 323818=drive (ctrl old) (operand old) (read_csr old)) in R. rewrite read_value in R.
 rewrite R. unfold PipelineZicsrRaw.result,covers.
 assert (C:(ctrl old=?2)||(ctrl old=?3)=true).
 { rewrite command. destruct O as (_&_&K&_).
   pose proof (proj2 (CsrNormalImmediate.instruction _ (proj1 (CsrPathRequest.code _) K))) as Kind.
   fold i x in Kind. unfold CsrNormalImmediate.command in Not1 |- *. destruct Kind as [G|[G|[G|[G|[G|[G|[]]]]]]];rewrite <-G in Not1 |- *;discriminate Not1 || reflexivity. }
 split.
 - intro X. apply Z.bits_inj'. intros n Nn. rewrite Z.land_spec.
   destruct (Z_lt_ge_dec n 32).
   + pose proof (proj1 (CsrNormalBitMatch.visible _ n _ _ _ ltac:(lia))
        (f_equal (fun a=>Z.testbit a n) X)) as D.
     unfold reads in D. rewrite C in D.
     destruct (Z.testbit (operand old) n);[apply andb_true_r|].
     rewrite (D eq_refl),Z.bits_0. reflexivity.
   + rewrite <-(Z.mod_small _ _ Bound),Z.mod_pow2_bits_high by lia. reflexivity.
 - intro Q. unfold drive. destruct (ctrl old=?2),(ctrl old=?3);
     rewrite ?Z.lor_0_r,?Z.land_0_r;try reflexivity.
   all: apply Z.bits_inj';intros n Nn;apply (f_equal (fun x=>Z.testbit x n)) in Q;
     cbn beta in Q;rewrite Z.land_spec in Q.
   1,2: rewrite Z.lor_spec; destruct (Z.testbit v n),(Z.testbit (operand old) n);reflexivity || discriminate.
   rewrite Z.land_spec,Z.bits_0. destruct (Z_lt_ge_dec n 32).
   + rewrite HumaCsrChecker.inv_bit by lia. destruct (Z.testbit v n),(Z.testbit (operand old) n);reflexivity || discriminate.
   + rewrite <-(Z.mod_small _ _ Bound),Z.mod_pow2_bits_high by lia. apply andb_false_r.
Qed.
Definition reduce := CsrPathRequest.write x && plain a.
Definition result := if reduce then
 Seip.stable (env j) old /\
 (bitSlice (word old 235483) 30 32=2 ->
  if bitSlice x 7 12=?0 then (CsrNormalImmediate.command x<>1 -> covers old v)
  else v=0)
 else PipelineZicsrEndpoints.result env s j.
Lemma zero:bitSlice x 7 12=0 ->
 (PipelineZicsrEndpoints.result env s j <-> result).
Proof.
 intro Z. unfold result,reduce,PipelineZicsrEndpoints.result,PipelineZicsrEndpoints.registers,
   bank,direct,bypass,ordinary,PipelineZicsrBefore.injection. fold old i x a.
 rewrite W,A,Z,Z.eqb_refl. cbn [orb andb].
 destruct (PipelineZicsrBefore.wide old x) eqn:B;cbn [negb].
 - assert (Q:bitSlice (word old 235483) 30 32=2 /\ CsrNormalImmediate.command x<>1).
   { unfold PipelineZicsrBefore.wide in B. rewrite andb_true_iff,negb_true_iff,Z.eqb_eq,Z.eqb_neq in B. exact B. }
   split.
   + intros [M _]. pose proof (consequence M) as R.
     exact (conj (proj1 (PipelineZicsrNarrow.adjusted _ _ _ A no_hart R) M)
       (fun _ _ =>proj1 (wide_match B) R)).
   + intros [S0 C]. pose proof (proj2 (wide_match B) (C (proj1 Q) (proj2 Q))) as R.
     exact (conj (proj2 (PipelineZicsrNarrow.adjusted _ _ _ A no_hart R) S0) I).
 - split;intros [S0 _];split;[exact S0| |exact S0|exact I].
   intros Q C. unfold PipelineZicsrBefore.wide in B. rewrite Q,Z.eqb_refl,(proj2 (Z.eqb_neq _ _) C) in B. discriminate.
Qed.
End Step.
Theorem exact init env s j (L:DutTrace.legal init env s (S j)) (N:StqFastTypeQNoA.rv32im s j)
 (O:PipelineZicsrRetire.operation env s j) (Y:PipelineZicsrPermit.normal env s j):
 PipelineZicsrEndpoints.result env s j <-> result env s j.
Proof.
 destruct (reduce env s j) eqn:B.
 - pose proof B as D. unfold reduce in D. apply andb_true_iff in D as [W A].
   set (x:=GprOriginMatch.insn (GprOrigin.source s j (Slots.slot (env(S j))))).
   destruct (Z.eqb_spec (bitSlice x 7 12) 0) as [Z|Z].
   + exact (zero _ _ _ _ L N O Y W A Z).
   + rewrite (PipelineZicsrNarrow.exact _ _ _ _ L N O Y).
     unfold PipelineZicsrNarrow.result,PipelineZicsrNarrow.strip,result.
     rewrite B,W,A. fold x. rewrite (proj2 (Z.eqb_neq _ _) Z). reflexivity.
 - unfold result. rewrite B. reflexivity.
Qed.
End PipelineZicsrPlainWrite.
