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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrEvent
  HumaDutCsrSlots0 HumaDutCsrExact HumaDutCsrAlias HumaDutCsrReadonly
  HumaDutCsrWrite HumaDutCsrIrq HumaDutCsrStep HumaDutEdge.
Import CsrRoute PhysicalEvent.
From Huma Require Import HumaDutCsr HumaDutCsrCommands HumaDutLoadCore HumaDutLoadDecode
  HumaDutCsrSlots1 HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4.
Import LoadLogic CsrCommands.
From Huma Require Import HumaDutBankRef HumaDutBankPins HumaDutEdgeRetire.
Import BankRef BankPins CsrWrite.
From Huma Require Import HumaDutBankDut HumaDutCsrPrecise HumaCsrBank HumaCsr.
Import PhysicalCsr.
Local Open Scope Z_scope.
From Huma Require Import HumaDutBankStep HumaDutCsrRead HumaDutCsrPins HumaDutLoadHistory
  HumaDutLoadFetch HumaDutRobFlags HumaDutReadRoute.
From Huma Require HumaEmbed.
From Huma Require Import HumaDutBankRead HumaDutTrapLogic HumaDutTrapAgreement HumaDutTrapPriority
  HumaDutTrapCases HumaDutLdEnable HumaDutInterrupt HumaDutRetire.
From Huma Require Import HumaDutPc HumaDutInput HumaDutSeqDecode.
From Huma Require Import HumaDutModeDut.
Import ModeDut.
From Huma Require Import HumaDutModeTrace.
From Huma Require Import HumaDutStatusBits HumaDutStatusData HumaDutStatusGate.
From Huma Require Import HumaDutArbMerge HumaDutWbBase.
From Huma Require Import HumaDutTrapNext HumaDutCsrNormalInject.
From Huma Require Import HumaCsrChecker HumaDutIrqEnabled.
From Huma Require Import HumaDutTrapNextWrite.
From Huma Require Import HumaDutIrqPack HumaDutIrqDeleg HumaDutIrqCapture HumaDutIrqCandidates.
From Huma Require Import HumaDutTrapNextReplay.
From Huma Require Import HumaDutTrapNextIrq HumaDutCsrNormalPort HumaDutSeip.
From Huma Require Import HumaDutCsrPathWrite HumaDutIrqBits HumaDutReadZero.
From Huma Require Import HumaDutCsrPathInject.
From Huma Require Import HumaDutCsrPathStep HumaDutGrant HumaDutCsrNormalBuffer HumaDutCsrNormalHistory
 HumaDutCsrNormalReadDut HumaDutCsrNormalData LatestVisibleWrite.

From Huma Require Import HumaDutCsrNormalAlias HumaDutCsrNormalMasks HumaDutCsrNormalAligned HumaDutCsrNormalBitMatch HumaDutCsrNormalTrim HumaDutCsrNormalImmediate HumaDutCsrNormalOrigin HumaDutCsrPathCommand.
Import StatusBits IrqPack CsrNormalData CsrNormalAlias.
Local Open Scope Z_scope.

From Huma Require Import HumaDutCsrPathMachine HumaDutCsrPathSupervisor.
Import CsrPathWrite CsrNormalInject CsrNormalAligned CsrNormalBitMatch CsrNormalPort.
From Huma Require Import HumaDutCsrPathTail HumaDutCsrNormalReadHead HumaDutCsrNormalReadSelect
 HumaDutCsrNormalReadResult HumaDutCsrNormalSkip HumaDutArbBus HumaDutReclaim HumaStoreChecker
 HumaDutCsrPathBits HumaDutCsrPathZicsr HumaDutCsrNormalMisaPolicy HumaDutChecker.

Import Bus.
Local Open Scope Z_scope.
From Huma Require Import HumaDutCsrPathView.
Import CsrPathBits CsrPathZicsr CsrNormalReadResult.
Module CsrPathReads.
Lemma supervisor_dut d old : observed d old -> supervisor old=true ->
 read_csr old=Z.land (Z.land (word old 235487) 0x222) (word old 235491).
Proof.
 intros H W. apply andb_true_iff in W as [_ W]. apply Z.eqb_eq in W.
 pose proof (CsrNormalReadDut.bus _ _ H) as X. rewrite W in X. cbn [Z.eqb Pos.eqb] in X.
 rewrite ?Z.lor_0_l,?Z.lor_0_r in X. rewrite X.
 pose proof (CsrPathMachine.data d old H 235487 848 846 ltac:(vm_compute;auto)) as U.
 assert (V:good d old 32 (node 235491) (word old 235491))
   by exact (PhysicalPc.get _ _ H 235491 32 848 850 ltac:(vm_compute;auto)).
 exact (CsrWrite.same _ _ _ _ (wiring32 d old H 57210 8 917 _ _ (clear_bits _ _ _ _ _ _ U V)
   ltac:(vm_compute;reflexivity))).
Qed.
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (k:nat).
Let old:=fst (s k).
Let st:=fst (s (S k)).
Let i:=Slots.slot (env (S k)).
Hypothesis L:DutTrace.legal start env s (S k).

Lemma supervisor_reads : supervisor old=true -> enabled st 0x144=true -> rv32 st -> read_csr old=prior st.
Proof.
 intros W E V. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [a T].
 destruct (IrqSample.captured _ _ _ _ L) as (X&_&_&D). fold old st in X,D.
 rewrite (CsrPathView.sip d st H V E),X,D,(supervisor_dut a old T W).
 apply Z.bits_inj. intro n. rewrite !Z.land_spec.
 destruct (Z.testbit 0x222 n);rewrite ?andb_false_r,?andb_false_l,?andb_true_r;reflexivity.
Qed.
Lemma machine_reads : machine old=true -> enabled st 0x344=true -> rv32 st ->
 prior st=Z.land (read_csr old) 0x222.
Proof.
 intros W E V. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [a T].
 pose proof (proj1 (IrqSample.captured _ _ _ _ L)) as X. fold old st in X.
 apply andb_true_iff in W as [_ W]. apply Z.eqb_eq in W.
 pose proof (CsrNormalReadDut.bus a old T) as R. rewrite W in R.
 cbn [Z.eqb Pos.eqb] in R. rewrite ?Z.lor_0_l,?Z.lor_0_r in R.
 rewrite (CsrPathView.mip d st H V E),X,R,<-Z.land_assoc. reflexivity.
Qed.
Hypothesis A:PhysicalGuard.active st.
Hypothesis C:CsrIrq.arbitration old st.
Hypothesis M:CsrIrq.taken old=false -> PhysicalChecker.matching old st i.
Hypothesis G:CsrNormalOrigin.correspondence s k old st i.
Hypothesis T:terminal st i=true.
Hypothesis V:mode st<>1 -> rv32 st.
Lemma need n : reads (mode st) n (CsrNormalAligned.selected st)=true -> rv32 st.
Proof. intro X. apply V. intro Y. rewrite Y in X. discriminate. Qed.
Lemma sip : supervisor old=true -> enabled st 0x144=true ->
 (CsrNormalMasks.check37 (env k) old st i <-> Seip.stable (env k) old).
Proof.
 intros W E. pose proof (sip_exact _ _ _ _ L A C M G T W E) as F0. fold old st i in F0. rewrite F0.
 unfold supervisor_ok,reads_at,Seip.stable. split;[intros [_ X];exact X|intro X;split;[|exact X]].
 intros _ R. rewrite (supervisor_reads W E (need 1 R)). reflexivity.
Qed.
Lemma mip : machine old=true -> enabled st 0x344=true ->
 (CsrNormalMasks.check37 (env k) old st i <->
 (flag (env k) 6=true -> flag (env k) 5=Z.testbit (CsrNormalPort.result old) 9)).
Proof.
 intros W E. pose proof (mip_exact _ _ _ _ L A C M G T W E) as F0. fold old st i in F0. rewrite F0.
 destruct (operands _ _ _ _ L A C M G 0x344 W E) as [P Q].
 assert (R:forall n,n=1 \/ n=5 \/ n=9 -> reads_at old st n).
 { intros n B N. rewrite (machine_reads W E (need n N)),Z.land_spec.
   destruct B as [->|[->| ->]];symmetry;apply andb_true_r. }
 rewrite (proj2 (CsrPathBits.matching old st 9 P Q ltac:(lia)) (R 9 ltac:(auto))).
 unfold machine_ok. split.
 - intros (_&_&J) F. rewrite F in J. exact J.
 - intro X. split;[apply R;auto|]. split;[apply R;auto|].
   destruct (flag (env k) 6);[apply X;reflexivity|apply R;auto].
Qed.
End Trace.
End CsrPathReads.
