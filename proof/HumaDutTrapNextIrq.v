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
Module TrapNextIrq.
Import TrapNextWrite.
Local Open Scope Z_scope.
Definition mie st := word st 235486.
Definition mid st := word st 235491.
Definition payload st := word st 323818.
Definition mw st := CsrReadonly.write st 0x304.
Definition sw st := CsrReadonly.write st 0x104.
Definition dw st := CsrReadonly.write st 0x303.
Definition mask (m:bool) deleg := if m then 0xaaa else Z.land deleg 0x222.
Definition put q bits x := Z.lor (band q (inv32 bits)) (band x bits).
Definition enables st q deleg :=
  if mw st || sw st then put q (mask (mw st) deleg) (payload st) else q.
Definition delegates st deleg :=
  if dw st then Z.land (payload st) 0x222 else deleg.
Definition m_gate := let t := IrqPack.pair (node 57273) in let u := join 4 2 t t in
  join 32 8 (join 24 4 (RV.lit 20 0) u) (join 8 4 u u).
Definition s_gate := IrqPack.soft 32 235491 848 850.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st 32).
Local Notation B := (PhysicalGuard.read d st).
Lemma gates : B 57273 (mw st) /\ B 57306 (sw st) /\ B 57283 (dw st).
Proof.
  split.
  - exact (CsrNormalInject.gate d st H 57273 235 57272 938 0x304
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)).
  - split.
    + exact (CsrNormalInject.gate d st H 57306 251 57305 954 0x104
        ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)).
    + exact (CsrNormalInject.gate d st H 57283 240 57282 943 0x303
        ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)).
Qed.
Lemma enables_data m : B 57273 m -> B 57306 (negb m) -> G (node 57337) (payload st).
Proof.
  intros A C.
  pose proof (PhysicalPc.get d st H 323818 32 198 9 ltac:(vm_compute;auto)) as W.
  pose proof (data_gate d st H 57331 27 57273 _ _ ltac:(vm_compute;reflexivity) A W) as X.
  pose proof (data_gate d st H 57336 67 57306 _ _ ltac:(vm_compute;reflexivity) C W) as Y.
  apply (StatusGate.union d st H 57337 316 22 57331 57336 _ _ _ ltac:(vm_compute;reflexivity) X Y).
  destruct m;[left|right];split;reflexivity.
Qed.
Lemma enables_mask m : B 57273 m -> B 57306 (negb m) -> G (node 57335) (mask m (mid st)).
Proof.
  intros A C.
  assert (X:G s_gate (Z.land (mid st) 0x222)).
  { split;[apply IrqSample.bound;[lia|reflexivity]|].
    exact (IrqPack.soft_value _ _ H 235491 848 850 32 ltac:(vm_compute;auto) (or_intror eq_refl)). }
  assert (Y:G m_gate (if m then 0xaaa else 0)).
  { split;[destruct m;lia|]. unfold ev,m_gate,IrqPack.pair,join,RV.cast,node.
    cbn [evalExpr]. unfold PhysicalGuard.read in A. rewrite A. destruct m;reflexivity. }
  assert (J:G (node 57334) (if m then 0 else Z.land (mid st) 0x222)).
  { assert (T:row_at cells 309 66 = Some (assignment 57334 32 (VExprBinOp VBinBAnd s_gate (mask32 57306))))
      by (vm_compute;reflexivity).
    destruct m.
    - apply (clear_mask _ _ H _ _ _ _ _ _ T X).
      unfold ev,mask32,EdgeRetire.twice,join,RV.cast,node. cbn [evalExpr].
      unfold PhysicalGuard.read in C. rewrite C. reflexivity.
    - exact (pass_mask _ _ H _ _ _ _ _ _ T X (all_bits d st 57306 C)). }
  pose proof (combine d st H 57335 316 21 m_gate (node 57334) _ _ ltac:(vm_compute;reflexivity) Y J) as V.
  destruct m;[exact V|rewrite Z.lor_0_l in V;exact V].
Qed.
Lemma merged_value m : B 57273 m -> B 57306 (negb m) ->
  G (node 57341) (put (mie st) (mask m (mid st)) (payload st)).
Proof.
  intros A C. destruct (enables_mask m A C) as [N M].
  assert (L : rd d st 57338 = value 32 (inv32 (mask m (mid st)))).
  { apply (compute _ _ H 57338 32 322 727 (VExprUniOp VUniNeg (RV.resize 32 (node 57335))) _
      ltac:(vm_compute;reflexivity)).
    apply resize_same;[lia|unfold inv32;lia|].
    pose proof (resize_same d st 32 (node 57335) _ ltac:(lia) N M) as K.
    unfold ev in *. cbn [evalExpr]. rewrite K. reflexivity. }
  pose proof (IrqEnabled.both d st 57339 325 176 (node 235486) (node 57338) _ _ H
    ltac:(vm_compute;reflexivity) (proj2 (PhysicalPc.get _ _ H 235486 32 848 845 ltac:(vm_compute;auto))) L) as Q.
  pose proof (IrqEnabled.both d st 57340 322 728 (node 57337) (node 57335) _ _ H
    ltac:(vm_compute;reflexivity) (proj2 (enables_data m A C)) M) as W.
  exact (combine d st H 57341 329 458 (node 57339) (node 57340) _ _ ltac:(vm_compute;reflexivity) Q W).
Qed.
Lemma mie_drive : G (node 323700) (enables st (mie st) (mid st)).
Proof.
  destruct gates as [M [S _]].
  pose proof (gate_or d st H 57333 309 65 57273 57306 _ _ ltac:(vm_compute;reflexivity) M S) as G0.
  assert (J: B 57342 (mw st || sw st)).
  { apply (compute _ _ H 57342 1 316 20 (VExprBinOp VBinBOr (RV.lit 1 0) (node 57333)) _
      ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in G0.
    rewrite G0. destruct (mw st || sw st);reflexivity. }
  pose proof (PhysicalPc.get d st H 235486 32 848 845 ltac:(vm_compute;auto)) as Q.
  pose proof (CsrReadonly.passthrough d st H 323704 912 235486 _ ltac:(vm_compute;reflexivity) Q) as Y.
  pose proof (PhysicalPc.get d st H 57341 32 329 458 ltac:(vm_compute;auto)) as P.
  pose proof (LoadLogic.mux d st H 323703 334 20 32 57333 (node 57341) (node 323704)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) G0 P Y) as A.
  pose proof (LoadLogic.mux d st H 323700 339 178 32 57342 (node 323703) (node 235486)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) J A Q) as V.
  unfold enables. destruct (mw st || sw st) eqn:E;[|exact V].
  assert (R:sw st = negb (mw st)).
  { destruct (mw st) eqn:T;[|exact E].
    unfold mw,sw,CsrReadonly.write in *. apply andb_true_iff in T as [_ T].
    apply Z.eqb_eq in T. rewrite T. apply andb_false_r. }
  rewrite R in S.
  rewrite <- (CsrWrite.same _ _ _ _ (merged_value _ M S)). exact V.
Qed.
Lemma mie_reset b v : B 2 b -> G (node 379634) v ->
  word st 323702 = if b then enables st (mie st) (mid st) else 0.
Proof.
  intros X Y.
  pose proof (LoadLogic.mux d st H 323701 343 19 32 2 (node 323700) (node 379634) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X mie_drive Y) as A.
  assert (O:G (RV.lit 32 0) 0) by (split;[lia|reflexivity]).
  pose proof (LoadLogic.mux d st H 323702 346 71 32 2 (node 323701) (RV.lit 32 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X A O) as V.
  rewrite (CsrWrite.same _ _ _ _ V). destruct b;reflexivity.
Qed.
Lemma mid_drive : IrqDeleg.valid st -> word st 323620 = delegates st (mid st).
Proof.
  intro V. destruct gates as [_ [_ G0]].
  pose proof (ReadRoute.bit_value _ _ _ _ G0) as E.
  unfold delegates. rewrite (IrqDeleg.update _ _ H), E.
  destruct (dw st) eqn:F;[|reflexivity].
  rewrite (IrqDeleg.write_value _ _ H V E).
  pose proof (data_gate d st H 57385 35 57283 _ _ ltac:(vm_compute;reflexivity) G0
    (PhysicalPc.get d st H 323818 32 198 9 ltac:(vm_compute;auto))) as W.
  rewrite (CsrWrite.same _ _ _ _ W). reflexivity.
Qed.
End Circuit.
Definition state st := (mie st,mid st).
Definition advance st q deleg :=
  if flag st 2 then (enables st q deleg,delegates st deleg) else (0,0).
Fixpoint replay (s:nat->IFF) j :=
  match j with
  | O => (0,0)
  | S k => let prev := replay s k in advance (fst (s k)) (fst prev) (snd prev)
  end.
Lemma step start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  state st = advance old (mie old) (mid old).
Proof.
  intros L old st.
  destruct (DutEdge.at_edge _ _ _ _ L) as [p [P U]].
  pose proof (DutEdge.previous _ _ _ _ L) as Q.
  destruct (DutInput.at_edge _ _ _ _ Q) as [d [H [I D]]].
  assert (T : row_at inputs 7 1288 = Some (RV.Eqn 379634 32 false None (RV.resize 32 (RV.lit 1 0))))
    by (vm_compute;reflexivity).
  assert (TD : row_at inputs 7 1262 = Some (RV.Eqn 379608 32 false None (RV.resize 32 (RV.lit 1 0))))
    by (vm_compute;reflexivity).
  destruct (D _ _ _ T) as [v [Y V]].
  destruct (D _ _ _ TD) as [w [X W]].
  assert (A : good d old 32 (node 379634) v) by exact (conj Y (eq_trans (I _ _ _ T) V)).
  assert (B0 : good d old 32 (node 379608) w) by exact (conj X (eq_trans (I _ _ _ TD) W)).
  destruct (D _ _ _ Retire.reset_row) as [z [B Z]].
  change (0<=z<2) in B. change (sfind 2 (env j) = value 1 z) in Z.
  assert (R : rd d old 2 = value 1 z) by exact (eq_trans (I _ _ _ Retire.reset_row) Z).
  assert (E : exists b, z=Z.b2z b).
  { assert (z=0 \/ z=1) as [->| ->] by lia;[exists false|exists true];reflexivity. }
  destruct E as [b ->].
  pose proof (EdgeRetire.capture p old st 235486 32 323702 848 845 346 71 P U
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)) as C.
  pose proof (EdgeRetire.capture p old st 235491 32 323622 848 850 339 171 P U
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)) as J.
  assert (T0:state st=(word old 323702,word old 323622)) by (unfold state,mie,mid,word;now rewrite C,J).
  unfold advance. rewrite T0,(ReadRoute.bit_value d old 2 b R),(mie_reset d old H b v R A),
    (IrqDeleg.reset d old H b w R B0).
  destruct b;[|reflexivity].
  rewrite (mid_drive d old H);[reflexivity|].
  destruct j as [|j];[|exact (IrqDeleg.reachable _ _ _ _ Q)].
  destruct Q as (m & ins & outs & rows & _ & _ & _ & _ & _ & R0 & _).
  discriminate (Retire.unique _ _ _ _ _ R0 (conj B Z)).
Qed.
Theorem reconstruction start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  state (fst (snapshots (S j))) = replay snapshots (S j).
Proof.
  induction j as [|j IH];intro L;rewrite (step _ _ _ _ L).
  - cbn [replay]. unfold advance. rewrite (TrapNextReplay.first_reset _ _ _ (DutEdge.previous _ _ _ _ L)).
    reflexivity.
  - change (advance (fst (snapshots (S j))) (mie (fst (snapshots (S j)))) (mid (fst (snapshots (S j)))) = advance (fst (snapshots (S j))) (fst (replay snapshots (S j))) (snd (replay snapshots (S j)))).
    rewrite <- (IH (DutEdge.previous _ _ _ _ L)). reflexivity.
Qed.
End TrapNextIrq.
