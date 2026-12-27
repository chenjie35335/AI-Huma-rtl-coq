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
From Huma Require Import HumaDutTrapNextIrq HumaDutIrqSources HumaDutIrqWinner HumaDutIrqExact
 HumaDutIrqAllow HumaDutPriority HumaDutIrqVector HumaDutModeRef HumaDutIrqCoverage
 HumaDutEpcStep HumaDutSeip HumaDutVector HumaDutChecker HumaDutReadTrace.
From Huma Require Import HumaDutTrapNextAdmits.
Module TrapNextVector.
Local Open Scope Z_scope.
Definition vector_key (m:bool) := if m then 0x305 else 0x105.
Definition current st (m:bool) := word st (if m then 235475 else 235477).
Definition writes st m := CsrReadonly.write st (vector_key m).
Definition step_value st m v :=
  if flag st 2 then if writes st m then word st 323818 else v else 0.
Section Circuit.
Variables d old:State.
Hypothesis H:observed d old.
Local Notation G := (good d old 32).
Local Notation B := (PhysicalGuard.read d old).
(* Both vector CSRs have a full-width write mask in rv32-legacy.
   The sampled D input is selected only on a real write. *)
Lemma drive q g en v out mid last n nq ng nv nout nmid nlast b x z w :
  located 848 nq q 32 -> located 325 nv v 32 ->
  row_at cells 309 ng = Some (eqn en (VExprBinOp VBinBOr (RV.lit 1 0) (node g))) ->
  row_at cells 329 nout = Some (assignment out 32 (VExprCond (node en) (node v) (node q))) ->
  row_at cells 334 nmid = Some (assignment mid 32 (VExprCond (node 2) (node out) (node n))) ->
  row_at cells 339 nlast = Some (assignment last 32 (VExprCond (node 2) (node mid) (RV.lit 32 0))) ->
  B 2 b -> B g w -> G (node n) x -> word old v = z ->
  word old last = (if b then if w then z else word old q else 0).
Proof.
  intros Q V E O M L R W X <-.
  assert (Y:B en w).
  { apply (compute _ _ H _ _ _ _ _ _ E).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in W.
    rewrite W. destruct w;reflexivity. }
  pose proof (LoadLogic.mux d old H _ _ _ _ _ _ _ _ _ _ O ltac:(lia) Y
    (PhysicalPc.get d old H _ _ _ _ V) (PhysicalPc.get d old H _ _ _ _ Q)) as A.
  pose proof (LoadLogic.mux d old H _ _ _ _ _ _ _ _ _ _ M ltac:(lia) R A X) as J.
  assert (Z0:G (RV.lit 32 0) 0) by (split;[lia|reflexivity]).
  pose proof (LoadLogic.mux d old H _ _ _ _ _ _ _ _ _ _ L ltac:(lia) R J Z0) as F.
  rewrite (CsrWrite.same _ _ _ _ F). destruct b;reflexivity.
Qed.
End Circuit.
Theorem step start env snapshots j m :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  current st m = step_value old m (current old m).
Proof.
  intros L old st.
  destruct (DutEdge.at_edge _ _ _ _ L) as [p [P U]].
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [I D]]].
  pose proof (Seip.input_bit d old (env j) 2 1 Retire.reset_row I D) as B.
  pose proof (ReadRoute.bit_value _ _ _ _ B) as F.
  unfold step_value. rewrite F.
  destruct (Vector.captured _ _ _ _ L) as [M S]. fold old st in M,S.
  unfold current,writes,vector_key. destruct m.
  - assert (T : row_at inputs 7 1325 = Some (RV.Eqn 379671 32 false None (RV.resize 32 (RV.lit 1 0))))
      by (vm_compute;reflexivity).
    destruct (D _ _ _ T) as [x [A X]].
    assert (Y : good d old 32 (node 379671) x) by exact (conj A (eq_trans (I _ _ _ T) X)).
    pose proof (CsrNormalInject.gate d old H 57266 232 57265 935 0x305
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as G.
    pose proof (BankDut.dut35 p old st P U) as V.
    change (word st 232793 = if CsrReadonly.write old 0x305 then word old 323818 else word st 232780) in V.
    rewrite M in V.
    assert (K : word old 323805 = word st 232793).
    { unfold word. rewrite (EdgeRetire.capture p old st 232793 32 323805 846 827 325 166 P U
        ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)). reflexivity. }
    rewrite <- K in V.
    assert (J: word st 235475 = word old 323804).
    { unfold word. now rewrite (EdgeRetire.capture p old st 235475 32 323804 848 834 339 169 P U
        ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)). }
    rewrite J,(drive d old H 235475 57266 57315 323805 323802 323803 323804 379671
      834 22 166 449 11 169 _ _ _ _
      ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) B G Y V).
    destruct (CsrReadonly.write old 0x305);reflexivity.
  - assert (T : row_at inputs 7 1238 = Some (RV.Eqn 379584 32 false None (RV.resize 32 (RV.lit 1 0))))
      by (vm_compute;reflexivity).
    destruct (D _ _ _ T) as [x [A X]].
    assert (Y : good d old 32 (node 379584) x) by exact (conj A (eq_trans (I _ _ _ T) X)).
    pose proof (CsrNormalInject.gate d old H 57289 243 57288 946 0x105
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as G.
    pose proof (BankDut.dut46 p old st P U) as V.
    change (word st 232799 = if CsrReadonly.write old 0x105 then word old 323818 else word st 232805) in V.
    rewrite S in V.
    assert (K : word old 323571 = word st 232799).
    { unfold word. rewrite (EdgeRetire.capture p old st 232799 32 323571 846 833 325 170 P U
        ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)). reflexivity. }
    rewrite <- K in V.
    assert (J: word st 235477 = word old 323570).
    { unfold word. now rewrite (EdgeRetire.capture p old st 235477 32 323570 848 836 339 173 P U
        ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)). }
    rewrite J,(drive d old H 235477 57289 57411 323571 323568 323569 323570 379584
      836 45 170 453 15 173 _ _ _ _
      ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) B G Y V).
    destruct (CsrReadonly.write old 0x105);reflexivity.
Qed.
(* Discard writes preceding reset and writes subsequently overwritten. *)
Fixpoint latest (s:nat->IFF) j m : option nat :=
  match j with
  | O => None
  | S k => if flag (fst (s k)) 2 then
      if writes (fst (s k)) m then Some k else latest s k m
    else None
  end.
Lemma source s j m k : latest s j m = Some k ->
  (k < j)%nat /\ flag (fst (s k)) 2 = true /\ writes (fst (s k)) m = true /\
  forall i, (k < i < j)%nat -> flag (fst (s i)) 2 = true /\ writes (fst (s i)) m = false.
Proof.
  induction j as [|j IH];cbn [latest];[discriminate|].
  destruct (flag (fst (s j)) 2) eqn:R;[|discriminate].
  destruct (writes (fst (s j)) m) eqn:W.
  - intro E. inversion E;subst. repeat split;auto;lia.
  - intro E. destruct (IH E) as (K&A&B&C). split;[lia|].
    split;[exact A|]. split;[exact B|]. intros i I.
    destruct (Nat.eq_dec i j) as [->|D];[auto|apply C;lia].
Qed.
Definition last_value (s:nat->IFF) j m :=
  match latest s j m with Some k => word (fst (s k)) 323818 | None => 0 end.
Theorem reconstruct_vector start env snapshots j m :
  DutTrace.legal start env snapshots (S j) ->
  current (fst (snapshots (S j))) m = last_value snapshots (S j) m.
Proof.
  induction j as [|j IH]; intro L; rewrite (step _ _ _ _ _ L);
    pose proof (DutEdge.previous _ _ _ _ L) as Q.
  - unfold step_value,last_value. cbn [latest].
    rewrite (TrapNextReplay.first_reset _ _ _ Q). reflexivity.
  - rewrite (IH Q). unfold step_value,last_value. cbn [latest].
    destruct (flag (fst (snapshots (S j))) 2);[destruct (writes (fst (snapshots (S j))) m)|];reflexivity.
Qed.
Lemma bits x : x mod 4 = 0 \/ x mod 4 = 1 <-> Z.testbit x 1 = false.
Proof.
  rewrite <- (Z.mod_pow2_bits_low x 2 1 ltac:(lia)).
  change (x mod 4 = 0 \/ x mod 4 = 1 <-> Z.testbit (x mod 4) 1 = false).
  pose proof (Z.mod_pos_bound x 4 ltac:(lia)).
  remember (x mod 4) as n. clear Heqn. assert (n=0 \/ n=1 \/ n=2 \/ n=3) by lia.
  destruct H0 as [->|[->|[->| ->]]];vm_compute;intuition discriminate.
Qed.
Import TrapNextIrq TrapNextAdmits.
Definition configured (s:nat->IFF) j :=
  forall k, latest s j (flag (fst (s j)) 57020) = Some k ->
    Z.testbit (word (fst (s k)) 323818) 1 = false.
Theorem available start env snapshots j i :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in
  Priority.event (env j) (env (S j)) old i ->
  (Vector.direct old \/ Vector.tv old mod 4 = 1 <-> configured snapshots j).
Proof.
  intros L old E.
  assert (A: Vector.tv old = current old (flag old 57020)).
  { unfold Vector.tv,current. destruct (flag old 57020);reflexivity. }
  unfold Vector.direct. rewrite A,bits.
  pose proof (past _ _ _ _ _ L E) as N.
  pose proof (DutEdge.previous _ _ _ _ L) as Q.
  unfold old,configured. destruct j as [|j];[contradiction|].
  rewrite (reconstruct_vector _ _ _ _ _ Q). unfold last_value.
  destruct (latest snapshots (S j) (flag (fst (snapshots (S j))) 57020)) as [k|].
  - split;[intros X l Y;inversion Y;subst;exact X|intro X;apply X;reflexivity].
  - split;[intros X k Y;discriminate|intros;reflexivity].
Qed.
Theorem all_ports start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in
  CsrIrq.taken old = true ->
  (discipline snapshots j \/ routes old (fst (replay snapshots j)) (snd (replay snapshots j))) ->
  (distinct (fst (replay snapshots j)) \/ no_tie old) ->
  configured snapshots j ->
  EpcStep.even old -> Seip.stable (env j) old ->
  PhysicalChecker.checked (fst (snapshots (S j))).
Proof.
  intros L old T A B V PC P.
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (ReadTrace.active_dec _ _ H) as [G|G];[|exact (PhysicalGuard.disabled _ _ _ _ L G)].
  pose proof (proj1 (EdgeRetire.active_iff _ _ _ _ L) G) as E.
  exact (TrapNextAdmits.all_ports _ _ _ _ L T A B (proj2 (available _ _ _ _ _ L E) V) PC P).
Qed.
End TrapNextVector.
