From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
Module ExMul.
(* The RV32 integer issue ports with XC_K_MUL are p0 and p2. In each of
   these arbiters multiply occupies bit zero, ahead of both ALU and CSR.
   The same priority network is used between the two multiplier stages. *)
Definition network w req inv add grant :=
  drives inv w (VExprUniOp VUniNeg (RV.resize w req)) /\
  drives add w (VExprBinOp VBinAdd (op inv) (RV.lit w 1)) /\
  drives grant w (VExprBinOp VBinBAnd req (op add)).
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation E := (ev d st).
Local Notation R := (rd d st).
Local Notation B := (PhysicalGuard.read d st).
Lemma priority w req inv add grant x y z v :
  network w req inv add grant ->
  E req = value w x ->
  (forall (q:RV.expr), E q = value w x ->
    E (RV.resize w (VExprUniOp VUniNeg (RV.resize w q))) = value w y) ->
  (forall (q:RV.expr), E q = value w y ->
    E (RV.resize w (VExprBinOp VBinAdd q (RV.lit w 1))) = value w z) ->
  (forall (q r:RV.expr), E q = value w x -> E r = value w z ->
    E (RV.resize w (VExprBinOp VBinBAnd q r)) = value w v) ->
  R (id grant) = value w v.
Proof.
  intros [T [U V]] X F G J.
  pose proof (Frame.compute _ _ H _ _ _ _ _ _ T (F _ X)) as Y.
  pose proof (Frame.compute _ _ H _ _ _ _ _ _ U (G (op inv) Y)) as Z.
  exact (Frame.compute _ _ H _ _ _ _ _ _ V (J req (op add) X Z)).
Qed.
Ltac arithmetic_step :=
  intros; unfold ev,RV.resize,RV.cast in *; cbn [evalExpr] in *;
  repeat match goal with
  | K : evalExpr _ _ _ _ _ _ = _ |- _ => progress rewrite K
  end; reflexivity.
Lemma priority2 a b i j k v :
  network 2 (join 2 1 (node a) (node b)) i j k ->
  B a v -> B b true -> R (id k) = value 2 1.
Proof.
  intros T A D.
  pose proof (join_value d st 1 1 (node a) (node b) (Z.b2z v) 1 ltac:(lia) ltac:(lia) A D) as X.
  destruct v.
  - exact (priority _ _ _ _ _ _ 0 1 _ T X ltac:(arithmetic_step) ltac:(arithmetic_step) ltac:(arithmetic_step)).
  - exact (priority _ _ _ _ _ _ 2 3 _ T X ltac:(arithmetic_step) ltac:(arithmetic_step) ltac:(arithmetic_step)).
Qed.
Lemma p2 : flag st 56756 = true -> R 53214 = value 2 1.
Proof.
  intro M. pose proof (tap_bit _ _ H 56756 339 154 ltac:(vm_compute;auto)) as D.
  rewrite M in D.
  exact (priority2 52840 56756 (L 53211 343 4) (L 53213 346 53) (L 53214 348 232) _
    ltac:(vm_compute;repeat constructor) (tap_bit _ _ H 52840 296 98 ltac:(vm_compute;auto)) D).
Qed.
Lemma p0 : flag st 56672 = true -> R 53194 = value 3 1.
Proof.
  intro M. pose proof (tap_bit _ _ H 56672 339 143 ltac:(vm_compute;auto)) as D.
  rewrite M in D.
  pose proof (join_value d st 1 1 (node 52753) (node 56672) (Z.b2z (flag st 52753)) 1
    ltac:(lia) ltac:(lia) (tap_bit _ _ H 52753 296 93 ltac:(vm_compute;auto)) D) as Y.
  pose proof (join_value d st 1 2 (node 52768) _ (Z.b2z (flag st 52768)) _
    ltac:(lia) ltac:(lia) (tap_bit _ _ H 52768 296 94 ltac:(vm_compute;auto)) Y) as X.
  assert (T:network 3 (join 3 2 (node 52768) (join 2 1 (node 52753) (node 56672)))
    (L 53192 343 1) (L 53193 346 41) (L 53194 348 221)) by (vm_compute;repeat constructor).
  destruct (flag st 52768),(flag st 52753).
  - exact (priority _ _ _ _ _ _ 0 1 _ T X ltac:(arithmetic_step) ltac:(arithmetic_step) ltac:(arithmetic_step)).
  - exact (priority _ _ _ _ _ _ 2 3 _ T X ltac:(arithmetic_step) ltac:(arithmetic_step) ltac:(arithmetic_step)).
  - exact (priority _ _ _ _ _ _ 4 5 _ T X ltac:(arithmetic_step) ltac:(arithmetic_step) ltac:(arithmetic_step)).
  - exact (priority _ _ _ _ _ _ 6 7 _ T X ltac:(arithmetic_step) ltac:(arithmetic_step) ltac:(arithmetic_step)).
Qed.
Lemma no_csr : flag st 56672 = true -> flag st 53436 = false.
Proof.
  intro M. pose proof (p0 M) as P.
  assert (N:B 53202 false).
  { apply (Frame.compute _ _ H 53202 1 352 180
      (VExprUniOp VUniOr (join 3 2 (VExprPriSelectConstRange (node 53194)
          (RV.num 2) (RV.num 2)) (RV.lit 2 0))) 0 ltac:(vm_compute;reflexivity)).
    unfold ev,node,join,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in P.
    rewrite P. reflexivity. }
  rewrite (ArbInteger.exact_select d st H 53436).
  change (flag st 53202 && flag st 53424 = false).
  now rewrite (ReadRoute.bit_value _ _ _ _ N).
Qed.
Lemma pipe0 : flag st 56645 = true -> R 56665 = value 2 1.
Proof.
  intro M. pose proof (tap_bit _ _ H 56645 309 8 ltac:(vm_compute;auto)) as D.
  rewrite M in D.
  exact (priority2 56657 56645 (L 56662 315 295) (L 56664 322 693) (L 56665 325 112) _
    ltac:(vm_compute;repeat constructor) (tap_bit _ _ H 56657 309 9 ltac:(vm_compute;auto)) D).
Qed.
Lemma pipe2 : flag st 56729 = true -> R 56748 = value 2 1.
Proof.
  intro M. pose proof (tap_bit _ _ H 56729 309 10 ltac:(vm_compute;auto)) as D.
  rewrite M in D.
  exact (priority2 56741 56729 (L 56746 315 298) (L 56747 322 695) (L 56748 325 114) _
    ltac:(vm_compute;repeat constructor) (tap_bit _ _ H 56741 309 11 ltac:(vm_compute;auto)) D).
Qed.
End Run.
End ExMul.
