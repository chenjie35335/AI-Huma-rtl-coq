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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
Import StqUpdate StqWrite StqTrace.
From Huma Require Import HumaDutStqDataSource HumaDutStqDataStage HumaDutStqDataReg
  HumaDutStqDataPrf HumaDutPrfBank HumaDutNpc.
From Huma Require HumaStoreChecker.
Import StqDataStage StqDataPrf.
Module StqDataSelect.
Record selector := Selector { rf:bank; unused:pin; skip:pin; bypass:pin; forwarded:pin;
  muxout:pin; dc:pin; temp:pin; match1:pin; match2:pin; value1:pin; value2:pin }.
Definition s0 := Selector bank0
  (Pin 51118 250 188) (Pin 51120 251 40) (Pin 51123 508 518) (Pin 51124 644 183)
  (Pin 331088 648 508) (Pin 381948 8 1352) (Pin 331089 649 585)
  (Pin 51121 266 9) (Pin 51122 505 532) (Pin 51060 307 196) (Pin 51117 643 401).
Definition s1 := Selector bank1
  (Pin 51315 269 545) (Pin 51317 270 381) (Pin 51320 508 519) (Pin 51321 644 184)
  (Pin 331039 648 509) (Pin 381933 8 1337) (Pin 331040 649 586)
  (Pin 51318 277 59) (Pin 51319 505 533) (Pin 51258 338 150) (Pin 51314 643 402).
Definition s2 := Selector bank2
  (Pin 51508 287 79) (Pin 51511 288 38) (Pin 51514 508 520) (Pin 51515 644 185)
  (Pin 330986 648 510) (Pin 381917 8 1321) (Pin 330987 649 587)
  (Pin 51512 295 1) (Pin 51513 505 534) (Pin 51451 356 71) (Pin 51507 643 403).
Definition lane s := core (rf s).
Definition used_tap s := read_field (uop (lane s)) 165 124.
Definition cert s :=
  proper 1 (used_tap s) /\ at_pin (match1 s) 1 /\ at_pin (match2 s) 1 /\
  at_pin (value1 s) 32 /\ at_pin (value2 s) 32 /\ at_pin (temp s) 32 /\ input_pin (dc s) /\
  drives (unused s) 1 (VExprUniOp VUniNot (tap_expr 1 (used_tap s))) /\
  drives (skip s) 1 (Npc.either (id (unused s)) (id (iszero (rf s)))) /\
  drives (bypass s) 1 (Npc.either (id (match1 s)) (id (match2 s))) /\
  drives (forwarded s) 32 (VExprBinOp VBinBOr (ref (value1 s)) (ref (value2 s))) /\
  drives (muxout s) 32 (VExprCond (ref (bypass s)) (ref (forwarded s)) (ref (out (rf s)))) /\
  drives (temp s) 32 (VExprCond (ref (skip s)) (ref (dc s)) (ref (muxout s))) /\
  drives (arg2 (lane s)) 32 (VExprCond (ref (skip s)) (RV.lit 32 0) (ref (temp s))).
Lemma checked : cert s0 /\ cert s1 /\ cert s2.
Proof. vm_compute. repeat constructor;discriminate. Qed.
Definition omit st s := negb (pick st 1 (used_tap s) =? 1) || (tagno st (rf s) =? 0).
Definition forward st s := flag_of st (match1 s) || flag_of st (match2 s).
Definition bypass_value st s := Z.lor (word st (id (value1 s))) (word st (id (value2 s))).
Definition selected st s :=
  if omit st s then 0 else if forward st s then bypass_value st s
  else PrfBank.read st (tagno st (rf s)).
Section Run.
Variables d st:State.
Hypothesis H : observed d st.
Hypothesis U : routed d st.
Local Notation G := (good d st).
Lemma merge a b p :
  at_pin a 32 -> at_pin b 32 ->
  drives p 32 (VExprBinOp VBinBOr (ref a) (ref b)) ->
  G 32 (ref p) (Z.lor (word st (id a)) (word st (id b))).
Proof.
  intros A B C. destruct (full _ _ H _ 32 ltac:(lia) A) as [X E].
  destruct (full _ _ H _ 32 ltac:(lia) B) as [Y F].
  split.
  - exact (HumaStoreChecker.bitwise_bounded Z.lor orb _ _ 32 Z.lor_spec eq_refl ltac:(lia) X Y).
  - apply (compute _ _ H _ _ _ _ _ _ C).
    apply resize_same;[lia|exact (HumaStoreChecker.bitwise_bounded Z.lor orb _ _ 32 Z.lor_spec eq_refl ltac:(lia) X Y)|].
    unfold ev in *. cbn [evalExpr]. rewrite E,F.
    set (x:=word st (id a)) in *. set (y:=word st (id b)) in *.
    change (value 32 (Z.lor ((x mod 2^32) mod 2^32) ((y mod 2^32) mod 2^32)) =
      value 32 (Z.lor x y)).
    now rewrite !Zmod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y).
Qed.
Lemma select_value s : cert s -> verified (rf s) ->
  StqDataReg.fresh st (lane s) = selected st s.
Proof.
  intros (P & M1 & M2 & V1 & V2 & T & D & A & B & C & E & G1 & G2 & G3) R.
  destruct (access _ _ H U _ R) as [Z RF].
  destruct (good_tap _ _ H 1 _ ltac:(lia) P) as [X Y].
  assert (N : PhysicalGuard.read d st (id (unused s)) (negb (pick st 1 (used_tap s) =? 1))).
  { apply (Stq.neg _ _ H _ _ _ A).
    change (0 <= pick st 1 (used_tap s) < 2) in X. rewrite Y.
    assert (pick st 1 (used_tap s)=0 \/ pick st 1 (used_tap s)=1) as [-> | ->] by lia;reflexivity. }
  pose proof (proj2 (Npc.either_ok _ _ H _ _ _ _ _ _ _ B N Z)) as O.
  fold (omit st s) in O.
  pose proof (proj2 (Npc.either_ok _ _ H _ _ _ _ _ _ _ C
    (StqWrite.flagbit _ _ H _ M1) (StqWrite.flagbit _ _ H _ M2))) as J.
  fold (forward st s) in J.
  pose proof (merge _ _ _ V1 V2 E) as FV. fold (bypass_value st s) in FV.
  destruct (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ G1 ltac:(lia) J FV RF) as [L K].
  pose proof (full _ _ H _ 32 ltac:(lia) T) as Temp.
  assert (O0 : G 32 (RV.lit 32 0) 0) by (split;[lia|reflexivity]).
  pose proof (proj2 (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ G3 ltac:(lia) O O0 Temp)) as W.
  unfold StqDataReg.fresh,selected. rewrite (result _ _ H _ _ _ _ G3 W).
  destruct (omit st s);[reflexivity|]. apply (result _ _ H _ _ _ _ G2).
  destruct (U _ _ _ D) as [x F].
  apply (compute _ _ H _ _ _ _ _ _ G2). apply resize_same;[lia|exact L|].
  unfold ev,ref,node. cbn [evalExpr]. unfold rd in O,F.
  unfold ev,ref,node in K. cbn [evalExpr] in K. now rewrite O,F,K.
Qed.
End Run.
End StqDataSelect.
