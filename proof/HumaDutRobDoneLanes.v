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
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutEdge HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutResultCheck.
Module RobPermit.
Record special := Special { flush : Z; fence : Z; wfi : Z }.
Definition names i := nth i [
 Special 58209 58214 58215; Special 58240 58245 58246;
 Special 58273 58278 58279; Special 58304 58309 58311;
 Special 58336 58341 58342; Special 58367 58373 58374;
 Special 58399 58404 58405; Special 58431 58436 58437] (Special 0 0 0).
Definition ordinary st i :=
 (((ready st i /\ flag st (flush (names i)) = false) /\ flag st (fence (names i)) = false) /\
    flag st (wfi (names i)) = false).
Definition permit i := nth i [58468;322270;322268;322266;322264;322262;322260;322258] 0.
Section Circuit.
Variables d st : State.
Hypothesis H : observed d st.
Lemma clear_gate k p n a b q r f u v P :
  implies_one d st a P -> located u v f 1 ->
  row_at cells q r = Some (eqn b (VExprUniOp VUniNot (node f))) ->
  row_at cells p n = Some (eqn k (VExprBinOp VBinLAnd (node a) (node b))) ->
  implies_one d st k (P /\ flag st f = false).
Proof.
  intros [x [A J]] T R M. pose proof (tap_bit d st H _ _ _ T) as B.
  assert (W : PhysicalGuard.read d st b (negb (flag st f))).
  { apply (compute _ _ H _ _ _ _ _ _ R).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr sfbits].
    unfold PhysicalGuard.read in B. rewrite B. destruct (flag st f);reflexivity. }
  eexists. split; [exact (CsrIrq.land d st H _ _ _ _ _ _ _ M A W)|].
  rewrite andb_true_iff, negb_true_iff. intuition.
Qed.
Lemma positioned : located 0 329 58569 1.
Proof. vm_compute;auto. Qed.
Local Definition test_e f p n k e := ResultCheck.drives_b f (P k p n) 1 e.
Local Definition test_w f p n k := ResultCheck.atw_b f (P k p n) 1.
Definition start_b f i k a b p n m q r :=
  test_e f 8%nat m a (VExprBinOp VBinGt (node 256600) (RV.lit 8 (Z.of_nat i))) &&
  test_e f q r b (VExprUniOp VUniNot (tap_expr 3 (RobFlags.row i 16))) &&
  test_e f p n k (VExprBinOp VBinLAnd (node a) (node b)).
Definition pass_b f k p n a b q r :=
  test_w f q r b && test_e f p n k (VExprBinOp VBinLAnd (node a) (node b)).
Definition clear_b f k p n a b q r g u v :=
  test_w f u v g && test_e f q r b (VExprUniOp VUniNot (node g)) &&
  test_e f p n k (VExprBinOp VBinLAnd (node a) (node b)).
Definition stop_b f k p n a b q r :=
  test_w f q r b && test_e f p n k (VExprCond (node b) (RV.lit 1 0) (node a)).
Lemma start_ok m i k a b p n j q r :
  (i<8)%nat -> start_b (ResultCheck.cache m) i k a b p n j q r=true ->
  implies_one d st k (ready st i).
Proof.
  unfold start_b. try unfold test_e. try unfold test_w. rewrite !andb_true_iff. intros I [[A B] C].
  exact (base d st H i k a b p n j q r I (ResultCheck.drives_ok _ _ _ _ A)
    (ResultCheck.drives_ok _ _ _ _ B) (ResultCheck.drives_ok _ _ _ _ C)).
Qed.
Lemma pass_ok m k p n a b q r Q :
  implies_one d st a Q -> pass_b (ResultCheck.cache m) k p n a b q r=true ->
  implies_one d st k Q.
Proof.
  unfold pass_b. try unfold test_e. try unfold test_w. rewrite andb_true_iff. intros I [A B].
  exact (gate d st H k p n a b q r Q I (ResultCheck.atw_ok _ _ _ A)
    (ResultCheck.drives_ok _ _ _ _ B)).
Qed.
Lemma clear_ok m k p n a b q r g u v Q :
  implies_one d st a Q -> clear_b (ResultCheck.cache m) k p n a b q r g u v=true ->
  implies_one d st k (Q /\ flag st g=false).
Proof.
  unfold clear_b. try unfold test_e. try unfold test_w. rewrite !andb_true_iff. intros I [[A B] C].
  exact (clear_gate k p n a b q r g u v Q I (ResultCheck.atw_ok _ _ _ A)
    (ResultCheck.drives_ok _ _ _ _ B) (ResultCheck.drives_ok _ _ _ _ C)).
Qed.
Lemma stop_ok m k p n a b q r Q :
  implies_one d st a Q -> stop_b (ResultCheck.cache m) k p n a b q r=true ->
  implies_one d st k Q.
Proof.
  unfold stop_b. try unfold test_e. try unfold test_w. rewrite andb_true_iff. intros I [A B].
  exact (veto d st H k p n a b q r Q I (ResultCheck.atw_ok _ _ _ A)
    (ResultCheck.drives_ok _ _ _ _ B)).
Qed.
Local Definition group0 f :=
  start_b f 0%nat 58462 58190 58191 222%nat 257%nat 978%nat 218%nat 274%nat &&
  clear_b f 58464 270%nat 421%nat 58462 58463 269%nat 581%nat 58209 268%nat 458%nat &&
  clear_b f 58466 277%nat 93%nat 58464 58465 250%nat 230%nat 58214 247%nat 151%nat &&
  clear_b f 58468 278%nat 657%nat 58466 58467 222%nat 262%nat 58215 218%nat 284%nat.
Local Definition group1 f :=
  start_b f 1%nat 58469 58221 58222 225%nat 8%nat 979%nat 218%nat 687%nat &&
  clear_b f 58471 270%nat 426%nat 58469 58470 269%nat 589%nat 58240 268%nat 467%nat &&
  clear_b f 58473 277%nat 97%nat 58471 58472 250%nat 255%nat 58245 247%nat 181%nat &&
  clear_b f 58476 278%nat 660%nat 58473 58475 225%nat 13%nat 58246 218%nat 697%nat &&
  pass_b f 58477 279%nat 524%nat 58476 58569 0%nat 329%nat &&
  stop_b f 322271 286%nat 43%nat 58477 58479 266%nat 40%nat &&
  stop_b f 322270 287%nat 112%nat 322271 58481 247%nat 153%nat.
Local Definition group2 f :=
  start_b f 2%nat 58482 58254 58255 228%nat 8%nat 980%nat 219%nat 71%nat &&
  clear_b f 58484 270%nat 429%nat 58482 58483 269%nat 593%nat 58273 268%nat 471%nat &&
  clear_b f 58486 277%nat 100%nat 58484 58485 250%nat 272%nat 58278 247%nat 204%nat &&
  clear_b f 58488 278%nat 663%nat 58486 58487 228%nat 13%nat 58279 219%nat 81%nat &&
  pass_b f 58489 279%nat 526%nat 58488 58569 0%nat 329%nat &&
  stop_b f 322269 286%nat 45%nat 58489 58491 267%nat 624%nat &&
  stop_b f 322268 287%nat 114%nat 322269 58493 250%nat 232%nat.
Local Definition group3 f :=
  start_b f 3%nat 58495 58285 58287 231%nat 8%nat 981%nat 219%nat 476%nat &&
  clear_b f 58497 270%nat 432%nat 58495 58496 269%nat 597%nat 58304 268%nat 475%nat &&
  clear_b f 58499 277%nat 103%nat 58497 58498 250%nat 289%nat 58309 247%nat 227%nat &&
  clear_b f 58501 278%nat 666%nat 58499 58500 231%nat 13%nat 58311 219%nat 486%nat &&
  pass_b f 58502 279%nat 528%nat 58501 58569 0%nat 329%nat &&
  stop_b f 322267 286%nat 47%nat 58502 58504 268%nat 55%nat &&
  stop_b f 322266 287%nat 116%nat 322267 58506 251%nat 80%nat.
Local Definition group4 f :=
  start_b f 4%nat 58508 58317 58318 234%nat 8%nat 982%nat 219%nat 883%nat &&
  clear_b f 58510 270%nat 435%nat 58508 58509 269%nat 601%nat 58336 268%nat 479%nat &&
  clear_b f 58512 277%nat 106%nat 58510 58511 250%nat 306%nat 58341 247%nat 250%nat &&
  clear_b f 58514 278%nat 669%nat 58512 58513 234%nat 13%nat 58342 219%nat 893%nat &&
  pass_b f 58515 279%nat 530%nat 58514 58569 0%nat 329%nat &&
  stop_b f 322265 286%nat 49%nat 58515 58517 268%nat 459%nat &&
  stop_b f 322264 287%nat 118%nat 322265 58519 266%nat 43%nat.
Local Definition group5 f :=
  start_b f 5%nat 58521 58349 58350 237%nat 8%nat 983%nat 220%nat 306%nat &&
  clear_b f 58523 270%nat 438%nat 58521 58522 269%nat 605%nat 58367 268%nat 483%nat &&
  clear_b f 58526 277%nat 109%nat 58523 58525 250%nat 323%nat 58373 247%nat 273%nat &&
  clear_b f 58528 278%nat 672%nat 58526 58527 237%nat 13%nat 58374 220%nat 316%nat &&
  pass_b f 58529 279%nat 532%nat 58528 58569 0%nat 329%nat &&
  stop_b f 322263 286%nat 51%nat 58529 58531 269%nat 582%nat &&
  stop_b f 322262 287%nat 120%nat 322263 58533 267%nat 627%nat.
Local Definition group6 f :=
  start_b f 6%nat 58534 58380 58381 240%nat 8%nat 984%nat 220%nat 717%nat &&
  clear_b f 58536 270%nat 441%nat 58534 58535 269%nat 609%nat 58399 268%nat 487%nat &&
  clear_b f 58538 277%nat 112%nat 58536 58537 250%nat 340%nat 58404 247%nat 296%nat &&
  clear_b f 58541 278%nat 675%nat 58538 58540 240%nat 13%nat 58405 220%nat 727%nat &&
  pass_b f 58542 279%nat 534%nat 58541 58569 0%nat 329%nat &&
  stop_b f 322261 286%nat 53%nat 58542 58544 270%nat 422%nat &&
  stop_b f 322260 287%nat 122%nat 322261 58546 268%nat 58%nat.
Local Definition group7 f :=
  start_b f 7%nat 58561 58412 58413 243%nat 8%nat 985%nat 221%nat 154%nat &&
  clear_b f 58563 270%nat 444%nat 58561 58562 269%nat 613%nat 58431 268%nat 491%nat &&
  clear_b f 58565 277%nat 115%nat 58563 58564 250%nat 357%nat 58436 247%nat 319%nat &&
  clear_b f 58568 278%nat 678%nat 58565 58567 243%nat 13%nat 58437 221%nat 164%nat &&
  pass_b f 58570 279%nat 536%nat 58568 58569 0%nat 329%nat &&
  stop_b f 322259 286%nat 55%nat 58570 58572 277%nat 94%nat &&
  stop_b f 322258 287%nat 124%nat 322259 58574 268%nat 462%nat.
Local Definition pages := [
    true;false;false;false;false;false;false;false;true;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;true;true;true;true;true;false;
    false;true;false;false;true;false;false;true;false;false;true;false;false;true;false;false;
    true;false;false;true;false;false;false;true;false;false;true;true;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;true;true;true;true;true;false;
    false;false;false;false;false;true;true;true;false;false;false;false;false;false;true;true].
Local Lemma packet : (let f:=ResultCheck.cache pages in
   group0 f && group1 f && group2 f && group3 f && group4 f && group5 f && group6 f && group7 f)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma lane0 : implies_one d st (permit 0) (ordinary st 0).
Proof.
  pose proof packet as S.
  apply andb_true_iff in S as [S _].
  apply andb_true_iff in S as [S _].
  apply andb_true_iff in S as [S _].
  apply andb_true_iff in S as [S _].
  apply andb_true_iff in S as [S _].
  apply andb_true_iff in S as [S _].
  apply andb_true_iff in S as [S _].
  apply andb_true_iff in S as [S A3].
  apply andb_true_iff in S as [S A2].
  apply andb_true_iff in S as [A0 A1].
  pose proof (start_ok pages 0%nat _ _ _ _ _ _ _ _ ltac:(lia) A0) as L0.
  pose proof (clear_ok pages _ _ _ _ _ _ _ _ _ _ _ L0 A1) as L1.
  pose proof (clear_ok pages _ _ _ _ _ _ _ _ _ _ _ L1 A2) as L2.
  pose proof (clear_ok pages _ _ _ _ _ _ _ _ _ _ _ L2 A3) as L3.
  exact L3.
Qed.
Lemma lane1 : implies_one d st (permit 1) (ordinary st 1).
Proof.
  pose proof packet as S.
  apply andb_true_iff in S as [S _].
  apply andb_true_iff in S as [S _].
  apply andb_true_iff in S as [S _].
  apply andb_true_iff in S as [S _].
  apply andb_true_iff in S as [S _].
  apply andb_true_iff in S as [S _].
  apply andb_true_iff in S as [_ S].
  apply andb_true_iff in S as [S A6].
  apply andb_true_iff in S as [S A5].
  apply andb_true_iff in S as [S A4].
  apply andb_true_iff in S as [S A3].
  apply andb_true_iff in S as [S A2].
  apply andb_true_iff in S as [A0 A1].
  pose proof (start_ok pages 1%nat _ _ _ _ _ _ _ _ ltac:(lia) A0) as L0.
  pose proof (clear_ok pages _ _ _ _ _ _ _ _ _ _ _ L0 A1) as L1.
  pose proof (clear_ok pages _ _ _ _ _ _ _ _ _ _ _ L1 A2) as L2.
  pose proof (clear_ok pages _ _ _ _ _ _ _ _ _ _ _ L2 A3) as L3.
  pose proof (pass_ok pages _ _ _ _ _ _ _ _ L3 A4) as L4.
  pose proof (stop_ok pages _ _ _ _ _ _ _ _ L4 A5) as L5.
  pose proof (stop_ok pages _ _ _ _ _ _ _ _ L5 A6) as L6.
  exact L6.
Qed.
Lemma lane2 : implies_one d st (permit 2) (ordinary st 2).
Proof.
  pose proof packet as S.
  apply andb_true_iff in S as [S _].
  apply andb_true_iff in S as [S _].
  apply andb_true_iff in S as [S _].
  apply andb_true_iff in S as [S _].
  apply andb_true_iff in S as [S _].
  apply andb_true_iff in S as [_ S].
  apply andb_true_iff in S as [S A6].
  apply andb_true_iff in S as [S A5].
  apply andb_true_iff in S as [S A4].
  apply andb_true_iff in S as [S A3].
  apply andb_true_iff in S as [S A2].
  apply andb_true_iff in S as [A0 A1].
  pose proof (start_ok pages 2%nat _ _ _ _ _ _ _ _ ltac:(lia) A0) as L0.
  pose proof (clear_ok pages _ _ _ _ _ _ _ _ _ _ _ L0 A1) as L1.
  pose proof (clear_ok pages _ _ _ _ _ _ _ _ _ _ _ L1 A2) as L2.
  pose proof (clear_ok pages _ _ _ _ _ _ _ _ _ _ _ L2 A3) as L3.
  pose proof (pass_ok pages _ _ _ _ _ _ _ _ L3 A4) as L4.
  pose proof (stop_ok pages _ _ _ _ _ _ _ _ L4 A5) as L5.
  pose proof (stop_ok pages _ _ _ _ _ _ _ _ L5 A6) as L6.
  exact L6.
Qed.
Lemma lane3 : implies_one d st (permit 3) (ordinary st 3).
Proof.
  pose proof packet as S.
  apply andb_true_iff in S as [S _].
  apply andb_true_iff in S as [S _].
  apply andb_true_iff in S as [S _].
  apply andb_true_iff in S as [S _].
  apply andb_true_iff in S as [_ S].
  apply andb_true_iff in S as [S A6].
  apply andb_true_iff in S as [S A5].
  apply andb_true_iff in S as [S A4].
  apply andb_true_iff in S as [S A3].
  apply andb_true_iff in S as [S A2].
  apply andb_true_iff in S as [A0 A1].
  pose proof (start_ok pages 3%nat _ _ _ _ _ _ _ _ ltac:(lia) A0) as L0.
  pose proof (clear_ok pages _ _ _ _ _ _ _ _ _ _ _ L0 A1) as L1.
  pose proof (clear_ok pages _ _ _ _ _ _ _ _ _ _ _ L1 A2) as L2.
  pose proof (clear_ok pages _ _ _ _ _ _ _ _ _ _ _ L2 A3) as L3.
  pose proof (pass_ok pages _ _ _ _ _ _ _ _ L3 A4) as L4.
  pose proof (stop_ok pages _ _ _ _ _ _ _ _ L4 A5) as L5.
  pose proof (stop_ok pages _ _ _ _ _ _ _ _ L5 A6) as L6.
  exact L6.
Qed.
Lemma lane4 : implies_one d st (permit 4) (ordinary st 4).
Proof.
  pose proof packet as S.
  apply andb_true_iff in S as [S _].
  apply andb_true_iff in S as [S _].
  apply andb_true_iff in S as [S _].
  apply andb_true_iff in S as [_ S].
  apply andb_true_iff in S as [S A6].
  apply andb_true_iff in S as [S A5].
  apply andb_true_iff in S as [S A4].
  apply andb_true_iff in S as [S A3].
  apply andb_true_iff in S as [S A2].
  apply andb_true_iff in S as [A0 A1].
  pose proof (start_ok pages 4%nat _ _ _ _ _ _ _ _ ltac:(lia) A0) as L0.
  pose proof (clear_ok pages _ _ _ _ _ _ _ _ _ _ _ L0 A1) as L1.
  pose proof (clear_ok pages _ _ _ _ _ _ _ _ _ _ _ L1 A2) as L2.
  pose proof (clear_ok pages _ _ _ _ _ _ _ _ _ _ _ L2 A3) as L3.
  pose proof (pass_ok pages _ _ _ _ _ _ _ _ L3 A4) as L4.
  pose proof (stop_ok pages _ _ _ _ _ _ _ _ L4 A5) as L5.
  pose proof (stop_ok pages _ _ _ _ _ _ _ _ L5 A6) as L6.
  exact L6.
Qed.
Lemma lane5 : implies_one d st (permit 5) (ordinary st 5).
Proof.
  pose proof packet as S.
  apply andb_true_iff in S as [S _].
  apply andb_true_iff in S as [S _].
  apply andb_true_iff in S as [_ S].
  apply andb_true_iff in S as [S A6].
  apply andb_true_iff in S as [S A5].
  apply andb_true_iff in S as [S A4].
  apply andb_true_iff in S as [S A3].
  apply andb_true_iff in S as [S A2].
  apply andb_true_iff in S as [A0 A1].
  pose proof (start_ok pages 5%nat _ _ _ _ _ _ _ _ ltac:(lia) A0) as L0.
  pose proof (clear_ok pages _ _ _ _ _ _ _ _ _ _ _ L0 A1) as L1.
  pose proof (clear_ok pages _ _ _ _ _ _ _ _ _ _ _ L1 A2) as L2.
  pose proof (clear_ok pages _ _ _ _ _ _ _ _ _ _ _ L2 A3) as L3.
  pose proof (pass_ok pages _ _ _ _ _ _ _ _ L3 A4) as L4.
  pose proof (stop_ok pages _ _ _ _ _ _ _ _ L4 A5) as L5.
  pose proof (stop_ok pages _ _ _ _ _ _ _ _ L5 A6) as L6.
  exact L6.
Qed.
Lemma lane6 : implies_one d st (permit 6) (ordinary st 6).
Proof.
  pose proof packet as S.
  apply andb_true_iff in S as [S _].
  apply andb_true_iff in S as [_ S].
  apply andb_true_iff in S as [S A6].
  apply andb_true_iff in S as [S A5].
  apply andb_true_iff in S as [S A4].
  apply andb_true_iff in S as [S A3].
  apply andb_true_iff in S as [S A2].
  apply andb_true_iff in S as [A0 A1].
  pose proof (start_ok pages 6%nat _ _ _ _ _ _ _ _ ltac:(lia) A0) as L0.
  pose proof (clear_ok pages _ _ _ _ _ _ _ _ _ _ _ L0 A1) as L1.
  pose proof (clear_ok pages _ _ _ _ _ _ _ _ _ _ _ L1 A2) as L2.
  pose proof (clear_ok pages _ _ _ _ _ _ _ _ _ _ _ L2 A3) as L3.
  pose proof (pass_ok pages _ _ _ _ _ _ _ _ L3 A4) as L4.
  pose proof (stop_ok pages _ _ _ _ _ _ _ _ L4 A5) as L5.
  pose proof (stop_ok pages _ _ _ _ _ _ _ _ L5 A6) as L6.
  exact L6.
Qed.
Lemma lane7 : implies_one d st (permit 7) (ordinary st 7).
Proof.
  pose proof packet as S.
  apply andb_true_iff in S as [_ S].
  apply andb_true_iff in S as [S A6].
  apply andb_true_iff in S as [S A5].
  apply andb_true_iff in S as [S A4].
  apply andb_true_iff in S as [S A3].
  apply andb_true_iff in S as [S A2].
  apply andb_true_iff in S as [A0 A1].
  pose proof (start_ok pages 7%nat _ _ _ _ _ _ _ _ ltac:(lia) A0) as L0.
  pose proof (clear_ok pages _ _ _ _ _ _ _ _ _ _ _ L0 A1) as L1.
  pose proof (clear_ok pages _ _ _ _ _ _ _ _ _ _ _ L1 A2) as L2.
  pose proof (clear_ok pages _ _ _ _ _ _ _ _ _ _ _ L2 A3) as L3.
  pose proof (pass_ok pages _ _ _ _ _ _ _ _ L3 A4) as L4.
  pose proof (stop_ok pages _ _ _ _ _ _ _ _ L4 A5) as L5.
  pose proof (stop_ok pages _ _ _ _ _ _ _ _ L5 A6) as L6.
  exact L6.
Qed.
End Circuit.
End RobPermit.
