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
From Huma Require Import HumaDutLoadCore HumaDutEdge HumaDutEdgeRetire
  HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrSlots0 HumaDutCsrEvent.
Import LoadLogic CsrRoute PhysicalEvent.
Module CsrReadonly.
Definition write st a := flag st 57254 && (word st 235494 =? a).
Definition unchanged st a data q := write st a = true -> word st data = word st q.
Definition stable_pair st :=
  unchanged st 0x301 57455 235483 /\ unchanged st 0xf14 57448 235482.
Lemma other_address st a data q :
  word st 235494 <> a -> unchanged st a data q.
Proof. unfold unchanged,write. rewrite andb_true_iff,Z.eqb_eq. tauto. Qed.
Lemma held st : flag st 57254 = false -> stable_pair st.
Proof. intro X. unfold stable_pair,unchanged,write. rewrite X. split;discriminate. Qed.
Section Paths.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation G := (good d st).
Local Notation B := (PhysicalGuard.read d st).
Lemma select k n a :
  row_at cells 8 n = Some (eqn k (test (node 235494) (RV.lit 12 a))) ->
  0 <= a < 2^12 -> B k (word st 235494 =? a).
Proof.
  intros T A. apply (compute _ _ H _ _ _ _ _ _ T).
  destruct (typed _ _ H 848 853 235494 12 ltac:(vm_compute;auto)) as [R [x [W X]]].
  unfold word. rewrite X. unfold ev,test,node,RV.resize,RV.cast.
  cbn [evalExpr sfbits]. unfold rd in R. rewrite R,X.
  change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z ((x mod 2^12) =? (a mod 2^12))))) =
    value 1 (Z.b2z (x =? a))).
  rewrite (Z.mod_small _ _ W),(Z.mod_small _ _ A). destruct (x =? a);reflexivity.
Qed.
Lemma passthrough k n x v :
  row_at cells 8 n = Some (assignment k 32
    (VExprCond (RV.lit 1 0) (RV.lit 32 0) (node x))) ->
  G 32 (node x) v -> G 32 (node k) v.
Proof.
  intros T [W X]. split; [exact W|].
  apply (compute _ _ H _ _ _ _ _ _ T).
  apply resize_same; [lia|exact W|].
  unfold ev. cbn [evalExpr]. fold (ev d st). rewrite X. reflexivity.
Qed.
Lemma sample next k w x p n q r y :
  DutEdge.updates d st next ->
  row_at cells p n = Some (EdgeRetire.register k w x) ->
  located q r x w -> 0 < w ->
  G w (node x) y -> word next k = y.
Proof.
  intros U T L W [_ Y]. unfold word.
  rewrite (EdgeRetire.capture _ _ _ _ _ _ _ _ _ _ H U T L W).
  rewrite <- (proj1 (typed _ _ H _ _ _ _ L)).
  change (rd d st x = value w y) in Y. now rewrite Y.
Qed.
Lemma bank next : DutEdge.updates d st next ->
  word next 232775 = word st 235483 /\
  word next 232788 = (if write st 0x301 then word st 57455 else word st 235483) /\
  word next 232771 = word st 235482 /\
  word next 232784 = (if write st 0xf14 then word st 57448 else word st 235482).
Proof.
  intro U. pose proof (tap_bit _ _ H 57254 302 524 ltac:(vm_compute;auto)) as E.
  assert (X235483 : G 32 (node 235483) (word st 235483)) by
    exact (good_tap _ _ H 32 (Tap 235483 32 None 848%nat 842%nat) ltac:(lia) ltac:(vm_compute;auto)).
  assert (X235482 : G 32 (node 235482) (word st 235482)) by
    exact (good_tap _ _ H 32 (Tap 235482 32 None 848%nat 841%nat) ltac:(lia) ltac:(vm_compute;auto)).
  assert (X57455 : G 32 (node 57455) (word st 57455)) by
    exact (good_tap _ _ H 32 (Tap 57455 32 None 322%nat 724%nat) ltac:(lia) ltac:(vm_compute;auto)).
  assert (X57448 : G 32 (node 57448) (word st 57448)) by
    exact (good_tap _ _ H 32 (Tap 57448 32 None 322%nat 723%nat) ltac:(lia) ltac:(vm_compute;auto)).
  pose proof (select 57301 952 769 ltac:(vm_compute;reflexivity) ltac:(lia)) as X57301.
  pose proof (gate_and _ _ H 57302 306 249 57254 57301 _ _
    ltac:(vm_compute;reflexivity) E X57301) as X57302.
  pose proof (passthrough 323413 934 235483 _ ltac:(vm_compute;reflexivity) X235483) as X323413.
  pose proof (mux _ _ H 323412 325 174 32 57302 (node 57455) (node 323413) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X57302 X57455 X323413) as X323412.
  pose proof (sample next 232775 32 235483 846 809 848 842 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) X235483) as Y232775.
  pose proof (sample next 232788 32 323412 846 822 325 174 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) X323412) as Y232788.
  pose proof (select 57299 951 3860 ltac:(vm_compute;reflexivity) ltac:(lia)) as X57299.
  pose proof (gate_and _ _ H 57300 306 248 57254 57299 _ _
    ltac:(vm_compute;reflexivity) E X57299) as X57300.
  pose proof (passthrough 323421 933 235482 _ ltac:(vm_compute;reflexivity) X235482) as X323421.
  pose proof (mux _ _ H 323420 325 173 32 57300 (node 57448) (node 323421) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X57300 X57448 X323421) as X323420.
  pose proof (sample next 232771 32 235482 846 805 848 841 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) X235482) as Y232771.
  pose proof (sample next 232784 32 323420 846 818 325 173 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) X323420) as Y232784.
  exact (conj Y232775 (conj Y232788 (conj Y232771 Y232784))).
Qed.
End Paths.
Theorem prior start env snapshots k :
  DutTrace.legal start env snapshots (S k) ->
  let old := fst (snapshots k) in let st := fst (snapshots (S k)) in
  let i := lane (env (S k)) in
  (unchanged old 0x301 57455 235483 -> PhysicalCsr.stable st i bank28) /\
  (unchanged old 0xf14 57448 235482 -> PhysicalCsr.stable st i bank32).
Proof.
  intros L old st i. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  destruct (bank d old H st U) as (A & B & C & D).
  split; intros X _.
  - change (word st 232788 = word st 232775). rewrite A,B.
    destruct (write old 0x301) eqn:E; [exact (X E)|reflexivity].
  - change (word st 232784 = word st 232771). rewrite C,D.
    destruct (write old 0xf14) eqn:E; [exact (X E)|reflexivity].
Qed.
Theorem at_most_one start env snapshots k :
  DutTrace.legal start env snapshots (S k) ->
  let st := fst (snapshots (S k)) in passes st 28 \/ passes st 32.
Proof.
  intros L st. destruct (prior _ _ _ _ L) as [A B].
  destruct (Z.eq_dec (word (fst (snapshots k)) 235494) 0x301) as [T|T].
  - right. apply (PhysicalCsr.readonly _ _ _ _ _ _ L pin32 ltac:(lia) eq_refl).
    apply B,other_address. lia.
  - left. apply (PhysicalCsr.readonly _ _ _ _ _ _ L pin28 ltac:(lia) eq_refl).
    apply A,other_address. exact T.
Qed.
End CsrReadonly.
