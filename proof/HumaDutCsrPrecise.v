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
Module CsrPrecise.
Section Comparisons.
Variables d st : State.
Hypothesis H : observed d st.
Lemma bounded c i j :
  wiring j c -> (i < 8)%nat -> 0 <= sampled st i c < 2^(width (bus c)).
Proof.
  intros (_ & _ & _ & P & Q & _) I.
  unfold sampled. destruct (terminal st i).
  - exact (proj1 (read_word _ _ H _ _ Q)).
  - exact (proj1 (read_word _ _ H _ _ P)).
Qed.
Lemma comparator p n r a b x y w :
  row_at cells p n = Some (eqn r (test (node a) (node b))) ->
  rd d st a = value w x -> rd d st b = value w y ->
  0 <= x < 2^w -> 0 <= y < 2^w ->
  sfind r st = one (Z.b2z (x =? y)).
Proof.
  intros T X Y U V. rewrite <- (read_eq _ _ _ (proj1 (lookup _ _ H _ _ _ T))).
  apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,test,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold rd in X,Y. rewrite X,Y.
  change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z ((x mod 2^w) =? (y mod 2^w))))) =
    one (Z.b2z (x =? y))).
  rewrite (Z.mod_small _ _ U),(Z.mod_small _ _ V). destruct (x =? y);reflexivity.
Qed.
Lemma exact_value j c i :
  PhysicalGuard.active st -> (27 <= j <= 61)%nat ->
  wiring j c -> (i < 8)%nat -> selected st i (bus c) ->
  (passes st j <-> sampled st i c = word st (spec c)).
Proof.
  intros Act J W I S.
  pose proof (bank_value _ _ H _ _ _ W I S) as X.
  pose proof (bounded _ _ _ W I) as U.
  destruct W as (_ & P & _ & _ & _ & R).
  destruct (read_word _ _ H _ _ R) as [V Y].
  pose proof (CsrExact.guards j J) as Guard. pose proof (pairs_exact j ltac:(lia)) as T.
  unfold tagged in T. unfold binding in P.
  destruct (pin_pair j) as [[[[[[p n] r] g] v] e]|]; [|contradiction].
  destruct e; try contradiction.
  match goal with op : VBinOp |- _ => destruct op end; try contradiction.
  destruct e1; try contradiction. destruct e2; try contradiction. destruct P as [-> ->].
  destruct T as [N [C O]]. pose proof (comparator _ _ _ _ _ _ _ _ C X Y U V) as Z0.
  pose proof (CsrAlias.driven H 115%nat 28%nat 334309 _ _ ltac:(vm_compute;auto) Guard) as G.
  assert (L : located p n r 1) by (unfold located;rewrite C;split;reflexivity).
  pose proof (CsrAlias.driven H _ _ _ _ _ L O) as D.
  assert (A0 : DutTrace.signal st g 1 1).
  { destruct (CsrExact.report _ _ H Act) as [B E]. split; [exact B|now rewrite G]. }
  unfold passes. rewrite (nth_error_nth _ _ [] N),Forall_cons_iff.
  split.
  - intros [B _]. destruct (B A0) as [_ F]. cbn [snd] in F. rewrite D,Z0 in F.
    destruct (Z.eqb_spec (sampled st i c) (word st (spec c)));[assumption|discriminate].
  - intros F. split; [|constructor]. intros _. split; [change (0 <= 1 < 2);lia|].
    cbn [snd]. now rewrite D,Z0,F,Z.eqb_refl.
Qed.
End Comparisons.
Theorem readonly start env snapshots k :
  DutTrace.legal start env snapshots (S k) ->
  let st := fst (snapshots (S k)) in let old := fst (snapshots k) in
  PhysicalGuard.active st ->
  (passes st 28 /\ passes st 32 <->
   (terminal st (lane (env (S k))) = true -> CsrWrite.hold old)).
Proof.
  intros L st old A. destruct (at_edge _ _ _ _ L) as [d H].
  destruct (Slots.on_trace _ _ _ _ L) as [I R].
  destruct (DutEdge.at_edge _ _ _ _ L) as [u [F U]].
  pose proof (exact_value d st H 28 bank28 _ A ltac:(lia) pin28 I (R _ (proj1 pin28))) as M.
  pose proof (exact_value d st H 32 bank32 _ A ltac:(lia) pin32 I (R _ (proj1 pin32))) as T.
  rewrite M,T, <- (CsrWrite.same_write u old F).
  destruct (CsrReadonly.bank u old F st U) as (P & Q & X & Y).
  unfold sampled,lane. cbn [post pre spec bank28 bank32]. rewrite P,Q,X,Y.
  unfold CsrReadonly.stable_pair,CsrReadonly.unchanged.
  destruct (terminal _ _), (CsrReadonly.write old 0x301), (CsrReadonly.write old 0xf14);
    intuition congruence.
Qed.
Definition contract old st i :=
  CsrIrq.arbitration old st /\ CsrExact.compatible st /\
  (terminal st i = true -> CsrWrite.hold old) /\ CsrStep.changes st i.
Theorem trace start env snapshots k :
  DutTrace.legal start env snapshots k ->
  (PhysicalGuard.active (fst (snapshots k)) ->
    contract (fst (snapshots (Nat.pred k))) (fst (snapshots k)) (lane (env k))) ->
  forall j, (25 <= j <= 61)%nat -> passes (fst (snapshots k)) j.
Proof.
  intros L C. apply (CsrStep.trace _ _ _ _ L).
  intro A. destruct (C A) as (E & B & W & T).
  split; [exact E|]. split; [exact B|]. split; [|exact T].
  intro N. destruct k.
  - destruct (at_edge _ _ _ _ L) as [d H].
    exact (proj2 (CsrWrite.same_write _ _ H) (W N)).
  - destruct (DutEdge.at_edge _ _ _ _ L) as [d [H _]].
    exact (proj2 (CsrWrite.same_write _ _ H) (W N)).
Qed.
End CsrPrecise.
Print Assumptions CsrPrecise.trace.
