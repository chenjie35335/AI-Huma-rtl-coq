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
From Huma Require Import HumaDutTrapNextIrq HumaDutCsrNormalPort HumaDutSeip HumaDutIrqBits.
Module CsrPathWrite.
Import TrapNextWrite TrapNextIrq.
Local Open Scope Z_scope.
Definition machine st := CsrReadonly.write st 0x344.
Definition supervisor st := CsrReadonly.write st 0x144.
Definition deleg st := if Z.testbit (word st 235491) 1 then 2 else 0.
Definition mask st (m:bool) := if m then 0xaaa else deleg st.
Definition m_gate := let t:=IrqPack.pair (node 57275) in let u:=join 4 2 t t in
 join 32 8 (join 24 4 (RV.lit 20 0) u) (join 8 4 u u).
Definition s_gate := join 32 2 (RV.lit 30 0) (IrqPack.pair (IrqPack.single 235491 32 848 850 1)).
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st 32).
Local Notation B := (PhysicalGuard.read d st).
Lemma gates : B 57275 (machine st) /\ B 57308 (supervisor st).
Proof.
 split.
 - exact (CsrNormalInject.gate d st H 57275 236 57274 939 0x344
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)).
 - exact (CsrNormalInject.gate d st H 57308 252 57307 955 0x144
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)).
Qed.
Lemma enables_data m : B 57275 m -> B 57308 (negb m) -> G (node 57350) (payload st).
Proof.
  intros A C.
  pose proof (PhysicalPc.get d st H 323818 32 198 9 ltac:(vm_compute;auto)) as W.
  pose proof (data_gate d st H 57345 28 57275 _ _ ltac:(vm_compute;reflexivity) A W) as X.
  pose proof (data_gate d st H 57349 70 57308 _ _ ltac:(vm_compute;reflexivity) C W) as Y.
  apply (StatusGate.union d st H 57350 316 25 57345 57349 _ _ _ ltac:(vm_compute;reflexivity) X Y).
  destruct m;[left|right];split;reflexivity.
Qed.
Lemma enables_mask m : B 57275 m -> B 57308 (negb m) -> G (node 57348) (mask st m).
Proof.
  intros A C.
  assert (X:G s_gate (deleg st)).
  { split;[unfold deleg;destruct (Z.testbit _ _);lia|].
    pose proof (IrqPack.one d st H 235491 32 848 850 1 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as J.
    replace (deleg st) with (parts 0 (parts (IrqBits.piece (word st 235491) 1) 0 1 1) 30 2)
      by (unfold IrqBits.piece,deleg;destruct (Z.testbit _ _); reflexivity).
    unfold s_gate,IrqPack.pair. apply (join_value d st 30 2);[lia|lia|reflexivity|].
    apply (join_value d st 1 1);[lia|lia|exact J|reflexivity]. }
  assert (Y:G m_gate (if m then 0xaaa else 0)).
  { split;[destruct m;lia|]. unfold ev,m_gate,IrqPack.pair,join,RV.cast,node.
    cbn [evalExpr]. unfold PhysicalGuard.read in A. rewrite A. destruct m;reflexivity. }
  assert (J:G (node 57347) (if m then 0 else deleg st)).
  { assert (T:row_at cells 309 69 = Some (assignment 57347 32 (VExprBinOp VBinBAnd s_gate (mask32 57308))))
      by (vm_compute;reflexivity).
    destruct m.
    - apply (clear_mask _ _ H _ _ _ _ _ _ T X).
      unfold ev,mask32,EdgeRetire.twice,join,RV.cast,node. cbn [evalExpr].
      unfold PhysicalGuard.read in C. rewrite C. reflexivity.
    - exact (pass_mask _ _ H _ _ _ _ _ _ T X (all_bits d st 57308 C)). }
  pose proof (combine d st H 57348 316 24 m_gate (node 57347) _ _ ltac:(vm_compute;reflexivity) Y J) as V.
  destruct m;[exact V|rewrite Z.lor_0_l in V;exact V].
Qed.
Lemma merged_value m : B 57275 m -> B 57308 (negb m) ->
  G (node 57354) (put (word st 235487) (mask st m) (payload st)).
Proof.
  intros A C. destruct (enables_mask m A C) as [N M].
  assert (L : rd d st 57351 = value 32 (inv32 (mask st m))).
  { apply (compute _ _ H 57351 32 322 730 (VExprUniOp VUniNeg (RV.resize 32 (node 57348))) _
      ltac:(vm_compute;reflexivity)).
    apply resize_same;[lia|unfold inv32;lia|].
    pose proof (resize_same d st 32 (node 57348) _ ltac:(lia) N M) as K.
    unfold ev in *. cbn [evalExpr]. rewrite K. reflexivity. }
  pose proof (IrqEnabled.both d st 57352 325 178 (node 235487) (node 57351) _ _ H
    ltac:(vm_compute;reflexivity) (proj2 (PhysicalPc.get _ _ H 235487 32 848 846 ltac:(vm_compute;auto))) L) as Q.
  pose proof (IrqEnabled.both d st 57353 322 731 (node 57350) (node 57348) _ _ H
    ltac:(vm_compute;reflexivity) (proj2 (enables_data m A C)) M) as W.
  exact (combine d st H 57354 329 460 (node 57352) (node 57353) _ _ ltac:(vm_compute;reflexivity) Q W).
Qed.
End Circuit.
Definition pending st x :=
 if machine st || supervisor st then
   put x (mask st (machine st)) (CsrNormalPort.result st) else x.
Lemma programmed start env s k :
 DutTrace.legal start env s k ->
 let st:=fst (s k) in CsrNormalInject.raw st=pending st (word st 235487).
Proof.
 intros L st. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 unfold pending,CsrNormalInject.raw.
 change ((if machine st || supervisor st then word st 57354 else word st 235487)=
  (if machine st || supervisor st then put (word st 235487) (mask st (machine st))
    (CsrNormalPort.result st) else word st 235487)).
 destruct (machine st || supervisor st) eqn:E;[|reflexivity].
 assert (R:supervisor st = negb (machine st)).
 { destruct (machine st) eqn:T;[|exact E].
   unfold machine,supervisor,CsrReadonly.write in *. apply andb_true_iff in T as [_ T].
   apply Z.eqb_eq in T. rewrite T. apply andb_false_r. }
 destruct (gates d st H) as [M S]. rewrite R in S.
 pose proof (CsrWrite.same d st _ _ (merged_value _ _ H _ M S)) as V.
 unfold payload in V. pose proof (CsrNormalPort.edge _ _ _ _ L) as P.
 fold st in P. rewrite <-P. exact V.
Qed.
Lemma put_bit x m y i : 0<=i<32 ->
 Z.testbit (put x m y) i = if Z.testbit m i then Z.testbit y i else Z.testbit x i.
Proof.
 intro R. unfold put,band. rewrite Z.lor_spec,!Z.land_spec,!Z.mod_pow2_bits_low,inv_bit by lia.
 destruct (Z.testbit m i);now rewrite ?andb_true_r,?andb_false_r,?orb_false_r,?orb_false_l.
Qed.
Lemma seip st x : Z.testbit (pending st x) 9 =
 if machine st then Z.testbit (CsrNormalPort.result st) 9 else Z.testbit x 9.
Proof.
 unfold pending. destruct (machine st);cbn [orb].
 - rewrite put_bit by lia. reflexivity.
 - destruct (supervisor st);[rewrite put_bit by lia|reflexivity].
   unfold mask,deleg. destruct (Z.testbit (word st 235491) 1);reflexivity.
Qed.
End CsrPathWrite.
