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
From Huma Require Import HumaDutSqNextPins HumaDutCsrIrq HumaDutReadTree HumaDutLoadAddress.
Import SqNextPins LoadLogic.
Module SqNextControl.
Local Opaque ports StqUpdate.all.
Record status := Status { sc : bool; passed : bool; suppressed : bool }.
Definition state st q := Status (lrsc st q) (sc_pass st q) (inhibit st q).
Definition clear := Status false false false.
Definition fresh st q := flag_of st (alloc (port_at q)).
Definition station st q := flag_of st (sta (port_at q)).
Definition atomic st q := grab st (sta_payload (port_at q)) 0 1 =? 1.
Definition commit st q := flag_of st (cm_go (route q)).
Definition resolve st q := grab st go q 1 =? 1.
Definition succeeds st q := flag_of st (pass5 (route q)).
Definition block_commit st q x :=
  suppressed x || (commit st q && (flush st || (sc x && negb (passed x)))).
Definition step st q x :=
  Status (if station st q then atomic st q else sc x)
         (if resolve st q then succeeds st q else passed x)
         (if resolve st q then negb (succeeds st q) else block_commit st q x).
Definition next st q x := if fresh st q then clear else step st q x.
Definition internal st q := step st q (state st q).
Definition packed st t x :=
  parts (parts (parts (word st (id (b7 t))) (word st (id (b6 t))) 1 1)
               (parts (word st (id (b5 t))) (word st (id (b4 t))) 1 1) 2 2)
        (parts (parts (word st (id (b3 t))) (Z.b2z (sc x)) 1 1)
               (parts (Z.b2z (passed x)) (Z.b2z (suppressed x)) 1 1) 2 2) 4 4.
Definition assembled st q := if fresh st q then 0 else packed st (route q) (internal st q).
Lemma fields st q :
  let w := assembled st q in let x := next st q (state st q) in
  cut w 2 1 = Z.b2z (sc x) /\ cut w 1 1 = Z.b2z (passed x) /\ cut w 0 1 = Z.b2z (suppressed x).
Proof.
  unfold assembled,next,internal,packed. destruct (fresh st q);[repeat split;reflexivity|].
  cbv zeta. repeat (rewrite cut_split by lia;
      cbv [Z.ltb Z.compare Pos.compare Pos.compare_cont Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double]).
  repeat rewrite cut_zero by lia.
  remember (step st q (state st q)) as x. destruct x as [[] [] []];repeat split;reflexivity.
Qed.
Section Logic.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Local Notation G := (good d st).
Local Notation K := (member (row_at cells)).
Local Notation T := (route_eq (row_at cells)).
Lemma old_bit q delta o : latch (row_at cells) q delta o ->
  B (id (old q delta)) (ff st q delta 1 =? 1).
Proof.
  intros [J [P _]].
  pose proof (StqWrite.flagbit d st H _ P) as R.
  destruct (full _ _ H _ 1 ltac:(lia) P) as [M _].
  unfold ff,flag_of,flag in *. rewrite <- J, (Z.mod_small _ _ M). exact R.
Qed.
Lemma show_bit (x:Z) : 0<=x<2 -> x = Z.b2z (x =? 1).
Proof. intro X. assert (x=0 \/ x=1) as [-> | ->] by lia;reflexivity. Qed.
Lemma sample p w o : K p w -> 0 <= o < w -> w < 2^32 ->
  G 1 (slice p w o 1) (Z.b2z (grab st p o 1 =? 1)).
Proof.
  intros P O W. pose proof (fragment d st H p w o 1 ltac:(lia) ltac:(lia) ltac:(lia) W P) as F.
  destruct F as [A E]. change (0<=grab st p o 1<2) in A.
  rewrite <- (show_bit (grab st p o 1) A).
  exact (conj A E).
Qed.
Lemma muxbit p e a b x y z :
  T p 1 (VExprCond e (ref a) (ref b)) ->
  G 1 e (Z.b2z x) -> B (id a) y -> B (id b) z ->
  B (id p) (if x then y else z).
Proof.
  intros P [_ X] A Y. apply (compute _ _ H _ _ _ _ _ _ P).
  unfold ev,ref,node,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in X.
  unfold PhysicalGuard.read in A,Y. rewrite X,A,Y. destruct x,y,z;reflexivity.
Qed.
Lemma controls q : 0 <= q < 64 ->
  let t := route q in let x := internal st q in
  B (id (set_sc t)) (sc x) /\ B (id (set_pass t)) (passed x) /\ B (id (set_sup t)) (suppressed x).
Proof.
  intros Q t x.
  destruct (valid _ Q) as (_ & _ & _ & _ & _ & CM & PA & _ & NO & FA & RE & MK & SU & LO & SC & PS & SP & _ & L1 & L2 & L3).
  fold t in CM,PA,NO,FA,RE,MK,SU,LO,SC,PS,SP.
  destruct (StqUpdate.valid _ Q) as (_ & _ & _ & _ & _ & _ & A & D & _).
  pose proof (old_bit _ _ _ L1) as X. pose proof (old_bit _ _ _ L2) as Y. pose proof (old_bit _ _ _ L3) as Z.
  pose proof (Stq.neg _ _ H _ _ _ NO Y) as N.
  pose proof (Stq.conjunction _ _ H _ _ _ _ _ FA X N) as F.
  pose proof (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto)) as Fl.
  pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ RE Fl F) as R.
  pose proof (Stq.conjunction _ _ H _ _ _ _ _ MK (StqWrite.flagbit _ _ H _ CM) R) as M.
  pose proof (gate_or _ _ H _ _ _ _ _ _ _ SU Z M) as C.
  pose proof (StqWrite.flagbit d st H _ PA) as V.
  pose proof (Stq.neg _ _ H _ _ _ LO V) as W.
  pose proof (sample go 64 q ltac:(vm_compute;auto) Q ltac:(lia)) as E.
  split; [|split].
  - exact (ReadTree.select_bit d st H _ _ _ _ _ _ _ _ _ SC (StqWrite.flagbit _ _ H _ A)
      (sample _ _ 0 D ltac:(lia) ltac:(lia)) (ReadTree.good_bit _ _ _ _ X)).
  - exact (muxbit _ _ _ _ _ _ _ PS E V Y).
  - exact (muxbit _ _ _ _ _ _ _ SP E W C).
Qed.
Lemma vector q : 0<=q<64 ->
  word st (id (bundle (route q))) = assembled st q.
Proof.
  intro Q. destruct (valid _ Q) as (U & V & W & X & Y & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & M & _).
  destruct (StqUpdate.valid _ Q) as [A _].
  destruct (controls q Q) as [F [P S]].
  apply (Stq.result d st H _ _ _ _ M).
  enough (D : G 8 (ref (bundle (route q))) (assembled st q)) by exact (proj2 D).
  refine (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ M ltac:(lia) (StqWrite.flagbit _ _ H _ A) _ _).
  - split;[lia|reflexivity].
  - apply (LoadAddress.combine _ _ 4 4);try lia.
    + apply (LoadAddress.combine _ _ 2 2);try lia.
      * apply (LoadAddress.combine _ _ 1 1);try lia.
        -- exact (full d st H _ 1 ltac:(lia) U).
        -- exact (full d st H _ 1 ltac:(lia) V).
      * apply (LoadAddress.combine _ _ 1 1);try lia.
        -- exact (full d st H _ 1 ltac:(lia) W).
        -- exact (full d st H _ 1 ltac:(lia) X).
    + apply (LoadAddress.combine _ _ 2 2);try lia.
      * apply (LoadAddress.combine _ _ 1 1);try lia.
        -- exact (full d st H _ 1 ltac:(lia) Y).
        -- exact (ReadTree.good_bit _ _ _ _ F).
      * apply (LoadAddress.combine _ _ 1 1);try lia.
        -- exact (ReadTree.good_bit _ _ _ _ P).
        -- exact (ReadTree.good_bit _ _ _ _ S).
Qed.
Lemma update after q delta o x :
  DutEdge.updates d st after -> 0<=q<64 -> 0<=o<8 ->
  K (bundle (route q)) 8 -> latch (row_at cells) q delta o ->
  cut (assembled st q) o 1 = Z.b2z x ->
  (ff after q delta 1 =? 1) = x.
Proof.
  intros N Q O M [J [_ A]] E.
  destruct (fragment _ _ H _ 8 o 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) M) as [B V].
  pose proof (resize_same d st 1 _ _ ltac:(lia) B V) as R.
  pose proof (N _ _ _ A eq_refl eq_refl _ R) as T0.
  cbn [RV.lhs] in T0. unfold ff,word. rewrite <- J,T0. unfold grab.
  change ((cut (word st (id (bundle (route q)))) o 1 mod 2^1 =? 1) = x).
  rewrite (vector _ Q),E. destruct x;reflexivity.
Qed.
End Logic.
Theorem on_trace start env snapshots j q :
  DutTrace.legal start env snapshots (S j) -> 0<=q<64 ->
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  state st q = next prev q (state prev q).
Proof.
  intros L Q prev st. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  destruct (valid _ Q) as (_ & _ & _ & _ & _ & _ & _ & B & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & X & Y & Z).
  destruct (fields prev q) as [S [P I]].
  change (Status (ff st q 8 1 =? 1) (ff st q 18 1 =? 1) (ff st q 19 1 =? 1) = next prev q (state prev q)).
  rewrite (update d prev H st q 8 2 _ U Q ltac:(lia) B X S),
    (update d prev H st q 18 1 _ U Q ltac:(lia) B Y P),
    (update d prev H st q 19 0 _ U Q ltac:(lia) B Z I).
  destruct (next prev q (state prev q));reflexivity.
Qed.
End SqNextControl.
