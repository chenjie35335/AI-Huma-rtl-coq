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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPc.
From Huma Require Import HumaDutTrapLogic.
From Huma Require Import HumaDutTrapLogic HumaDutTrapPriority HumaDutCapture
  HumaDutFenceBank HumaDutFence HumaDutEdge HumaDutPriority.
From Huma Require Import HumaDutFenceNext HumaDutWbBase HumaDutIrqWindow
  HumaDutTrapCases HumaDutTrapAgreement.
Module FenceControl.
Import RobFlags TrapPriority.
Definition head st := kind st 0 = 8 \/ kind st 0 = 13 \/ kind st 0 = 12.
Definition normal st := EdgeRetire.rob_valid st 0 = 1 /\ flag st 89897 = false.
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma inv k p n a x :
  row_at cells p n = Some (eqn k (VExprUniOp VUniNot (node a))) ->
  B a x -> B k (negb x).
Proof.
  intros T X. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,node,RV.resize,RV.cast. cbn [evalExpr sfbits].
  unfold PhysicalGuard.read in X. rewrite X. destruct x;reflexivity.
Qed.

Lemma head_mark : head st -> B 58214 true.
Proof.
  intro T.
  pose proof (kind_eq d st H 58210 281 8 ltac:(vm_compute;reflexivity) ltac:(lia)) as X.
  pose proof (kind_eq d st H 58211 282 13 ltac:(vm_compute;reflexivity) ltac:(lia)) as Y.
  pose proof (kind_eq d st H 58213 283 12 ltac:(vm_compute;reflexivity) ltac:(lia)) as Z.
  pose proof (gate_or d st H 58212 222 261 58210 58211 _ _ ltac:(vm_compute;reflexivity) X Y) as M.
  pose proof (gate_or d st H 58214 247 151 58212 58213 _ _ ltac:(vm_compute;reflexivity) M Z) as N.
  destruct T as [T|[T|T]]; rewrite T in N; exact N.
Qed.

Lemma group_off : head st -> rd d st 58582 = value 8 0.
Proof.
  intro T.
  pose proof (gate_or d st H 58445 269 580 58209 58214 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit d st H 58209 268 458 ltac:(vm_compute;auto)) (head_mark T)) as X.
  rewrite orb_true_r in X.
  pose proof (gate_or d st H 58446 270 420 58445 58215 _ _ ltac:(vm_compute;reflexivity)
    X (tap_bit d st H 58215 218 284 ltac:(vm_compute;auto))) as Y.
  pose proof (inv 58460 277 92 58446 _ ltac:(vm_compute;reflexivity) Y) as Z.
  pose proof (CsrIrq.land d st H 58461 278 656 58459 58460 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit d st H 58459 121 366 ltac:(vm_compute;auto)) Z) as G.
  change (B 58461 (flag st 58459 && false)) in G. rewrite andb_false_r in G.
  destruct (IrqWindow.vector d st H) as [x V].
  apply (compute _ _ H 58582 8 295 230 (VExprCond (node 58461) IrqWindow.mask (RV.lit 8 0)) _
    ltac:(vm_compute;reflexivity)).
  apply resize_same;[lia|lia|]. unfold ev,node. cbn [evalExpr].
  unfold ev in V. unfold PhysicalGuard.read in G. rewrite G,V. reflexivity.
Qed.

Lemma single : head st -> EdgeRetire.rob_valid st 0 = 1 -> B 58454 true.
Proof.
  intros T R. pose proof (tap_bit d st H 58454 286 41 ltac:(vm_compute;auto)) as J.
  destruct (flag st 58454);[exact J|].
  assert (O : good d st 8 (RV.lit 8 1) 1) by (split;[lia|reflexivity]).
  assert (N : good d st 8 (node 58582) 0) by (split;[lia|exact (group_off T)]).
  pose proof (proj2 (mux d st H 58583 296 549 8 58454 (RV.lit 8 1) (node 58582) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) J O N)) as M.
  unfold EdgeRetire.rob_valid, word in R. rewrite (WbBase.observed_pin _ _ _ _ _ M) in R.
  discriminate R.
Qed.

Lemma drained : head st -> normal st -> B 158364 false.
Proof.
  intros T [R N].
  destruct (CsrIrq.actual d st H) as [A X].
  rewrite (ReadRoute.bit_value _ _ _ _ X) in N. apply orb_false_iff in N as [I _].
  rewrite I in A.
  pose proof (CsrIrq.land d st H 58451 250 229 58214 158364 _ _ ltac:(vm_compute;reflexivity)
    (head_mark T) (tap_bit d st H 158364 13 435 ltac:(vm_compute;auto))) as M.
  pose proof (inv 58452 251 77 58451 _ ltac:(vm_compute;reflexivity) M) as U.
  pose proof (CsrIrq.land d st H 58453 279 522 58450 58452 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit d st H 58450 278 655 ltac:(vm_compute;auto)) U) as Y.
  pose proof (CsrIrq.lor d st H 58454 286 41 58447 58453 _ _ ltac:(vm_compute;reflexivity) A Y) as J.
  pose proof (ReadRoute.bit_value _ _ _ _ J) as D.
  rewrite (ReadRoute.bit_value _ _ _ _ (single T R)) in D.
  pose proof (tap_bit d st H 158364 13 435 ltac:(vm_compute;auto)) as B0.
  destruct (flag st 158364);[destruct (flag st 58450);discriminate D|exact B0].
Qed.
Lemma flush : (kind st 0 = 13 \/ kind st 0 = 12) ->
   EdgeRetire.rob_valid st 0 = 1 -> flag st 89879 = true.
Proof.
  intros T R.
  pose proof (kind_eq d st H 89883 293 12 ltac:(vm_compute;reflexivity) ltac:(lia)) as Y.
  pose proof (kind_eq d st H 89884 294 13 ltac:(vm_compute;reflexivity) ltac:(lia)) as Z.
  pose proof (gate_or d st H 89872 251 84 89871 89883 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit d st H 89871 250 236 ltac:(vm_compute;auto)) Y) as A.
  pose proof (gate_or d st H 89873 266 47 89872 89884 _ _ ltac:(vm_compute;reflexivity) A Z) as C.
  assert (F : B 89873 true).
  { destruct T as [K|K]; rewrite K in C; destruct (flag st 89871);exact C. }
  pose proof (gate_or d st H 89874 267 630 89873 89877 _ _ ltac:(vm_compute;reflexivity)
    F (tap_bit d st H 89877 218 289 ltac:(vm_compute;auto))) as A5.
  pose proof (gate_or d st H 89875 268 60 89874 89894 _ _ ltac:(vm_compute;reflexivity)
    A5 (tap_bit d st H 89894 250 235 ltac:(vm_compute;auto))) as A6.
  pose proof (RobFlags.either d st H (Result.P 89876 268 463)
    (node 89875) (RobFlags.field 0 5) _ _ ltac:(vm_compute;reflexivity) A6
    (RobFlags.field_at d st H 0 5 ltac:(lia) ltac:(lia))) as A7.
  pose proof (CsrIrq.lor d st H 89878 269 585 89876 58447 _ _ ltac:(vm_compute;reflexivity)
     A7 (proj1 (CsrIrq.actual d st H))) as W.
  exact (ReadRoute.bit_value _ _ _ _ (CsrIrq.land d st H 89879 287 110 58454 89878 _ _
    ltac:(vm_compute;reflexivity) (single (or_intror T) R) W)).
Qed.

Lemma clean : (kind st 0 = 13 \/ kind st 0 = 12) ->
  normal st -> FenceNext.regular st.
Proof.
  intros K [R N]. pose proof (flush K R) as F.
  rewrite (ReadRoute.bit_value _ _ _ _ (TrapAgreement.exception d st H)) in N.
  unfold TrapCases.rob in N. rewrite F in N.
  apply orb_false_iff in N as [A N].
  change (TrapCases.pf (pages st) || on st 0 12 || (kind st 0 =? 9) || (kind st 0 =? 10) = false) in N.
  rewrite !orb_false_iff in N. destruct N as [[[P B0] _] _].
  refine (conj _ (conj B0 (conj A F))).
  pose proof (proj1 (good_tap _ _ H 3 triple ltac:(lia)
    ltac:(vm_compute;repeat constructor;discriminate))) as X.
  change (0 <= pages st < 8) in X.
  assert (pages st = 0 \/ pages st = 1 \/ pages st = 2 \/ pages st = 3 \/
          pages st = 4 \/ pages st = 5 \/ pages st = 6 \/ pages st = 7) by lia.
  destruct H0 as [Z | [Z | [Z | [Z | [Z | [Z | [Z | Z]]]]]]];rewrite Z in P;[exact Z|..];discriminate.
Qed.
End Run.
Theorem broadcast start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  normal old ->
  (kind old 0 = 13 -> source st i fencei = 1) /\
  (kind old 0 = 12 -> source st i sfence = 1).
Proof.
  intros L N old st Q.
  destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
  destruct (FenceNext.broadcast _ _ _ _ i L N) as [X Y].
  split; intro K.
  - exact (X K (clean d old H (or_introl K) Q)).
  - exact (Y K (clean d old H (or_intror K) Q)).
Qed.
End FenceControl.
