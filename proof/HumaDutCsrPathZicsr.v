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

From Huma Require Import HumaDutCsrPathBits HumaDutCsrNormalExecute HumaDutCsrNormalIssue HumaDutChecker.
Module CsrPathZicsr.
Import CsrPathBits CsrNormalMasks.
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (k:nat).
Let old:=fst (s k).
Let st:=fst (s (S k)).
Let i:=Slots.slot (env (S k)).
Hypothesis L:DutTrace.legal start env s (S k).
Hypothesis A:PhysicalGuard.active st.
Theorem aliases :
 (PhysicalEvent.passes st 37 <-> check37 (env k) old st i) /\
 (PhysicalEvent.passes st 51 <-> check37 (env k) old st i).
Proof.
 pose proof (CsrAlias.aliases _ _ _ _ 37 51 L ltac:(right;right;left;reflexivity)) as Alias.
 change (PhysicalEvent.passes st 37 <-> PhysicalEvent.passes st 51) in Alias. rewrite <-Alias.
 enough (X:PhysicalEvent.passes st 37 <-> check37 (env k) old st i) by exact (conj X X).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (Slots.on_trace _ _ _ _ L) as [Bound R].
 rewrite (CsrPrecise.exact_value d st H 37 bank37 i A ltac:(lia) pin37 Bound (R _ (proj1 pin37))).
 pose proof (proj2 (reference37 d st H A)) as Ref.
 change (sfind 100545 st = value 32 (value37 st)) in Ref.
 assert (Z: word st 100545=value37 st) by (unfold word at 1;rewrite Ref;reflexivity).
 pose proof (proj1 (IrqSample.captured _ _ _ _ L)) as X.
 pose proof (captured37 _ _ _ _ L) as B. fold st old in B,X.
 change ((if terminal st i then word st 232787 else word st 232774)=word st 100545 <-> check37 (env k) old st i).
 rewrite Z,B,X. split;[intros D _;exact D|exact (resolve37 _ _ _ _ X)].
Qed.
Hypothesis C:CsrIrq.arbitration old st.
Hypothesis M:CsrIrq.taken old = false -> PhysicalChecker.matching old st i.
Hypothesis G:CsrNormalOrigin.correspondence s k old st i.
Lemma operands a : CsrReadonly.write old a=true -> enabled st a=true ->
 ctrl old=mode st /\ operand old=selected st.
Proof.
 intros W E.
 destruct (CsrNormalOrigin.issued _ _ _ _ L A C M _ W E G) as (F & I & D).
 destruct (CsrNormalHistory.trace _ _ _ _ _ L A W) as (_ & _ & _ & P & Q).
 destruct (CsrNormalImmediate.trace _ _ _ _ _ L A E) as [Y Z0].
 split.
 - unfold CsrNormalBuffer.op in P. rewrite F in P. exact (eq_trans P (eq_sym Y)).
 - unfold CsrNormalBuffer.src in Q. rewrite I in Q.
   unfold old,st,i. rewrite Q,Z0. fold st i in D |- *. unfold CsrNormalImmediate.source.
   destruct (4 <=? LoadHistory.funct3 (LoadFetch.raw st i));exact D.
Qed.
Hypothesis T:terminal st i=true.
Lemma compare : check37 (env k) old st i <->
 packed (pending old (word old 235487))
   (if flag (env k) 6 then flag (env k) 5 else Z.testbit (pending old (word old 235487)) 9)
 = value37 st.
Proof.
 pose proof (proj1 (IrqSample.captured _ _ _ _ L)) as X.
 pose proof (programmed _ _ _ _ (DutEdge.previous _ _ _ _ L)) as P.
 fold st old in P,X.
 rewrite <-P. change (check37 (env k) old st i <-> mip (env k) old = value37 st).
 assert (Y:expect37 (env k) old st i=mip (env k) old) by (unfold expect37;rewrite T;reflexivity).
 rewrite <-Y. split;[exact (resolve37 _ _ _ _ X)|intros E _;exact E].
Qed.
Lemma mip_exact : machine old=true -> enabled st 0x344=true ->
 (check37 (env k) old st i <-> machine_ok (env k) old st).
Proof.
 intros W E. destruct (operands 0x344 W E) as [P Q].
 assert (N:enabled st 0x144=false).
 { unfold enabled in *. apply andb_true_iff in E as [E _]. apply andb_true_iff in E as [_ E].
   apply Z.eqb_eq in E. rewrite E,andb_false_r. reflexivity. }
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj1 (IrqSample.captured _ _ _ _ L)) as X. fold st old in X.
 rewrite compare. unfold value37. rewrite N,E,(CsrPathMachine.value d st H _ X).
 exact (machine_case _ _ _ P Q W).
Qed.
Lemma sip_exact : supervisor old=true -> enabled st 0x144=true ->
 (check37 (env k) old st i <-> supervisor_ok (env k) old st).
Proof.
 intros W E. destruct (operands 0x144 W E) as [P Q].
 assert (N:machine old=false).
 { unfold machine,supervisor,CsrReadonly.write in *. apply andb_true_iff in W as [_ W].
   apply Z.eqb_eq in W. rewrite W,andb_false_r. reflexivity. }
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (IrqSample.captured _ _ _ _ L) as (X&_&_&D). fold st old in X,D.
 rewrite compare. unfold value37. rewrite E,(CsrPathSupervisor.value d st H),X.
 unfold CsrPathSupervisor.mask. rewrite D. exact (supervisor_case _ _ _ P Q N W).
Qed.
End Trace.
End CsrPathZicsr.
