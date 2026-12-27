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
From Huma Require Import HumaDutEdge HumaDutEdgeRetire HumaDutReadLanes.
Module ReadZero.
Import Bus.
Record link := L { id : Z; page : nat; idx : nat }.
Definition atwidth l w := located (page l) (idx l) (id l) w.
Definition drives l w e := row_at cells (page l) (idx l) = Some (assignment (id l) w e).
Definition saves l w x := row_at cells (page l) (idx l) = Some (EdgeRetire.register (id l) w (id x)).
Definition t l w o := Tap (id l) w (Some o) (page l) (idx l).
Definition op l := node (id l).
Definition la a b : RV.expr := VExprBinOp VBinLAnd a b.
Definition keep w e := VExprCond (node 2) e (RV.lit w 0).
Definition not5 e : RV.expr := VExprUniOp VUniNot e.
Record chain := Chain { off : Z; rob : link; nz : link; valid : link; lt32 : link; allow : link;
  masked : link; addr : link; en : link; dest : link; is_zero : link; hit : link; data : link; bank : link }.
Definition table c prev :=
  proper 6 (t (rob c) 147 108) /\ proper 5 (t (rob c) 147 108) /\
  proper 1 (Tap 183667 8 (Some (off c)) 309 303) /\
  drives (nz c) 1 (VExprUniOp VUniOr (tap_expr 6 (t (rob c) 147 108))) /\
  drives (valid c) 1 (la (tap_expr 1 (Tap 183667 8 (Some (off c)) 309 303)) (op (nz c))) /\
  drives (lt32 c) 1 (VExprBinOp VBinLt (tap_expr 6 (t (rob c) 147 108)) (RV.lit 6 32)) /\
  drives (allow c) 1 (la (op (valid c)) (op (lt32 c))) /\
  drives (masked c) 1 (keep 1 (op (allow c))) /\
  drives (addr c) 5 (keep 5 (tap_expr 5 (t (rob c) 147 108))) /\
  saves (en c) 1 (masked c) /\ saves (dest c) 5 (addr c) /\
  drives (is_zero c) 1 (not5 (op (dest c))) /\
  drives (hit c) 1 (la (op (en c)) (op (is_zero c))) /\
  atwidth (data c) 32 /\
  drives (bank c) 32 (VExprCond (op (hit c)) (op (data c)) (op prev)).
Lemma width_of l w e : drives l w e -> atwidth l w.
Proof. unfold drives, atwidth,located. intros ->; destruct w as [|[j|j|]|]; split; reflexivity. Qed.
Lemma bool1 x : 0 <= x < 2^1 -> exists b, x=Z.b2z b.
Proof. change (0 <= x < 2 -> exists b, x=Z.b2z b). intro X. assert (x=0 \/ x=1) as [-> | ->] by lia;
  [exists false|exists true];reflexivity. Qed.
Lemma low5 x : bitSlice x 108 113 = bitSlice x 108 114 mod 32.
Proof.
  rewrite !bitSlice_alt by lia. unfold bitSlice'.
  change ((x / 2^108) mod 32 = (x / 2^108) mod 64 mod 32).
  apply Znumtheory.Zmod_div_mod; [lia|lia|exists 2;reflexivity].
Qed.
Section Eval.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation R l w x := (rd d st (id l) = value w x).
Local Notation E e w x := (ev d st e = value w x).
Lemma logical l a b x y : drives l 1 (la a b) -> E a 1 (Z.b2z x) -> E b 1 (Z.b2z y) ->
  R l 1 (Z.b2z (x && y)).
Proof.
  intros T A B. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold la,ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in A,B.
  rewrite A,B. destruct x,y;reflexivity.
Qed.
Lemma masked_value l w e b x : drives l w (keep w e) -> 0<w -> 0<=x<2^w ->
  rd d st 2 = value 1 (Z.b2z b) -> E e w x -> R l w (if b then x else 0).
Proof.
  intros T W X A B. apply (compute _ _ H _ _ _ _ _ _ T).
  apply Pack.resize_same; [lia|destruct b;lia|].
  unfold ev,keep,node. cbn [evalExpr]. unfold rd in A. unfold ev in B.
  rewrite A,B. destruct b;reflexivity.
Qed.
Lemma tests l m a x : drives l 1 (VExprUniOp VUniOr a) ->
  drives m 1 (VExprBinOp VBinLt a (RV.lit 6 32)) -> E a 6 x -> 0<=x<2^6 ->
  R l 1 (Z.b2z (negb (x =? 0))) /\ R m 1 (Z.b2z (x <? 32)).
Proof.
  intros U V A X. split; [apply (compute _ _ H _ _ _ _ _ _ U)|apply (compute _ _ H _ _ _ _ _ _ V)];
    unfold ev,RV.resize,RV.cast;cbn [evalExpr];unfold ev in A; rewrite A;
    assert (K : x = Z.of_nat (Z.to_nat x)) by lia;
    assert (N : (Z.to_nat x < 64)%nat) by lia;
    rewrite K;remember (Z.to_nat x) as i;do 64 (destruct i;[reflexivity|]);lia.
Qed.
Lemma check l a x : drives l 1 (not5 a) -> E a 5 x -> 0<=x<2^5 ->
  R l 1 (Z.b2z (x =? 0)).
Proof.
  intros T A X. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,RV.resize,RV.cast,not5;cbn [evalExpr];unfold ev in A; rewrite A.
  change (value 1 (Z.land ((Z.b2z ((x mod 2^5) =? 0) mod 2) mod 2) 1) = value 1 (Z.b2z (x =? 0))).
  rewrite (Z.mod_small _ _ X). destruct (x =? 0);reflexivity.
Qed.
End Eval.
Lemma no_hit x b (r : bool) : 0<=x<2^6 ->
  ((if r then b && negb (x =? 0) && (x <? 32) else false)
    && ((if r then x mod 32 else 0) =? 0)) = false.
Proof.
  intro X. destruct r,b;try reflexivity. change (0<=x<64) in X.
  destruct (x <? 32) eqn:L; [apply Z.ltb_lt in L|now rewrite andb_false_r].
  rewrite Z.mod_small by lia. destruct (x =? 0);reflexivity.
Qed.
Section Step.
Variables d a f st next : State.
Hypotheses (H : observed d st) (F : observed f next) (J : observed a st)
  (U : DutEdge.updates a st next).
Variable r : bool.
Hypothesis Reset : rd d st 2 = value 1 (Z.b2z r).
Lemma transfer l w m x : saves l w m -> atwidth m w -> 0<w ->
  rd d st (id m) = value w x -> rd f next (id l) = value w x.
Proof.
  intros A B W R. rewrite (proj1 (typed _ _ H _ _ _ _ B)) in R.
  rewrite (read_eq _ _ _ (proj1 (lookup _ _ F _ _ _ A))).
  exact (eq_trans (EdgeRetire.capture _ _ _ _ _ _ _ _ _ _ J U A B W) R).
Qed.
Lemma advance c prev : table c prev -> rd f next (id prev) = value 32 0 ->
  rd f next (id (bank c)) = value 32 0.
Proof.
  intros (P & T & G & N & V & M & A & B & D & W & Y & Z & I & Q & K) Zero.
  destruct (good_tap _ _ H 6 _ ltac:(lia) P) as [X Xv].
  destruct (good_tap _ _ H 5 _ ltac:(lia) T) as [S Sv].
  destruct (good_tap _ _ H 1 _ ltac:(lia) G) as [O Ov].
  destruct (bool1 _ O) as [b E]. rewrite E in Ov.
  destruct (tests _ _ H _ _ _ _ N M Xv X) as [L1 L2].
  pose proof (logical _ _ H _ _ _ _ _ V Ov L1) as L3.
  pose proof (logical _ _ H _ _ _ _ _ A L3 L2) as L4.
  assert (BZ : forall v, 0<=Z.b2z v<2^1) by (destruct v;cbn;lia).
  pose proof (masked_value _ _ H _ 1 _ _ _ B ltac:(lia)
    (BZ _)
    Reset L4) as L5.
  pose proof (masked_value _ _ H _ 5 _ _ _ D ltac:(lia) S Reset Sv) as L6.
  pose proof (transfer _ _ _ _ W (width_of _ _ _ B) ltac:(lia) L5) as L7.
  pose proof (transfer _ _ _ _ Y (width_of _ _ _ D) ltac:(lia) L6) as L8.
  pose proof (check _ _ F _ _ _ Z L8 ltac:(destruct r;lia)) as L9.
  replace (if r then Z.b2z (b && negb (pick st 6 (t (rob c) 147 108) =? 0) &&
     (pick st 6 (t (rob c) 147 108) <? 32)) else 0)
    with (Z.b2z (if r then b && negb (pick st 6 (t (rob c) 147 108) =? 0) &&
     (pick st 6 (t (rob c) 147 108) <? 32) else false)) in L7 by (destruct r;reflexivity).
  pose proof (logical _ _ F _ _ _ _ _ I L7 L9) as L10.
  assert (E5 : pick st 5 (t (rob c) 147 108) = pick st 6 (t (rob c) 147 108) mod 32) by apply low5.
  rewrite E5, (no_hit _ b r X) in L10.
  destruct (typed _ _ F _ _ _ _ Q) as [TQ [v [Bounds Value]]].
  exact (WbBase.choose _ _ (drive _ _ F) (lookup _ _ F) _ _ _ _ _ _ false v 0 K L10
    Bounds ltac:(lia) (eq_trans TQ Value) Zero).
Qed.
End Step.
Definition origin := (L 234164 847%nat 842%nat).
Definition lane0 := Chain 0
  (L 57950 217%nat 42%nat) (L 173781 218%nat 382%nat) (L 173782 316%nat 58%nat) (L 173783 218%nat 383%nat)
  (L 173784 322%nat 756%nat) (L 359841 325%nat 204%nat) (L 359840 218%nat 686%nat) (L 234212 847%nat 890%nat)
  (L 234204 847%nat 882%nat) (L 173881 13%nat 146%nat) (L 173882 56%nat 220%nat) (L 173792 110%nat 471%nat) (L 358730 116%nat 396%nat).
Lemma checked0 : table lane0 origin.
Proof. vm_compute; repeat constructor; discriminate. Qed.
Definition lane1 := Chain 1
  (L 57966 217%nat 43%nat) (L 173794 218%nat 783%nat) (L 173795 316%nat 59%nat) (L 173796 218%nat 784%nat)
  (L 173797 322%nat 757%nat) (L 359838 325%nat 205%nat) (L 359837 219%nat 70%nat) (L 234213 847%nat 891%nat)
  (L 234205 847%nat 883%nat) (L 173883 13%nat 178%nat) (L 173884 56%nat 252%nat) (L 173805 110%nat 472%nat) (L 358729 120%nat 122%nat).
Lemma checked1 : table lane1 (bank lane0).
Proof. vm_compute; repeat constructor; discriminate. Qed.
Definition lane2 := Chain 2
  (L 57983 217%nat 44%nat) (L 173807 219%nat 167%nat) (L 173808 316%nat 60%nat) (L 173809 219%nat 168%nat)
  (L 173810 322%nat 758%nat) (L 359834 325%nat 206%nat) (L 359833 219%nat 475%nat) (L 234214 847%nat 892%nat)
  (L 234206 847%nat 884%nat) (L 173885 13%nat 210%nat) (L 173886 56%nat 284%nat) (L 173818 110%nat 473%nat) (L 358728 122%nat 687%nat).
Lemma checked2 : table lane2 (bank lane1).
Proof. vm_compute; repeat constructor; discriminate. Qed.
Definition lane3 := Chain 3
  (L 57999 217%nat 45%nat) (L 173819 219%nat 572%nat) (L 173820 316%nat 61%nat) (L 173821 219%nat 573%nat)
  (L 173822 322%nat 759%nat) (L 359825 325%nat 207%nat) (L 359824 219%nat 882%nat) (L 234215 847%nat 893%nat)
  (L 234207 847%nat 885%nat) (L 173888 13%nat 242%nat) (L 173889 56%nat 316%nat) (L 173830 110%nat 474%nat) (L 358727 125%nat 235%nat).
Lemma checked3 : table lane3 (bank lane2).
Proof. vm_compute; repeat constructor; discriminate. Qed.
Definition lane4 := Chain 4
  (L 58015 217%nat 46%nat) (L 173831 219%nat 979%nat) (L 173832 316%nat 62%nat) (L 173833 219%nat 980%nat)
  (L 173834 322%nat 760%nat) (L 359822 325%nat 208%nat) (L 359821 220%nat 305%nat) (L 234216 847%nat 894%nat)
  (L 234208 847%nat 886%nat) (L 173890 13%nat 274%nat) (L 173891 56%nat 348%nat) (L 173842 110%nat 475%nat) (L 358726 130%nat 58%nat).
Lemma checked4 : table lane4 (bank lane3).
Proof. vm_compute; repeat constructor; discriminate. Qed.
Definition lane5 := Chain 5
  (L 58031 217%nat 47%nat) (L 173844 220%nat 402%nat) (L 173845 316%nat 63%nat) (L 173846 220%nat 403%nat)
  (L 173847 322%nat 761%nat) (L 359818 325%nat 209%nat) (L 359817 220%nat 716%nat) (L 234217 847%nat 895%nat)
  (L 234209 847%nat 887%nat) (L 173892 13%nat 306%nat) (L 173893 56%nat 380%nat) (L 173855 110%nat 476%nat) (L 358724 132%nat 147%nat).
Lemma checked5 : table lane5 (bank lane4).
Proof. vm_compute; repeat constructor; discriminate. Qed.
Definition lane6 := Chain 6
  (L 58047 217%nat 48%nat) (L 173857 220%nat 813%nat) (L 173858 316%nat 64%nat) (L 173859 220%nat 814%nat)
  (L 173860 322%nat 762%nat) (L 359809 325%nat 210%nat) (L 359808 221%nat 153%nat) (L 234218 847%nat 896%nat)
  (L 234210 847%nat 888%nat) (L 173894 13%nat 338%nat) (L 173896 56%nat 412%nat) (L 173867 110%nat 477%nat) (L 358723 133%nat 775%nat).
Lemma checked6 : table lane6 (bank lane5).
Proof. vm_compute; repeat constructor; discriminate. Qed.
Lemma zero_after start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  forall i, (i<8)%nat -> ReadLanes.bank_read (fst (snapshots (S j))) i 0 = 0.
Proof.
  intro Legal.
  destruct (DutEdge.at_edge _ _ _ _ Legal) as [a [J U]].
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ Legal)) as [d [H [A B]]].
  destruct (Frame.at_edge _ _ _ _ Legal) as [f F].
  destruct (B _ _ _ Retire.reset_row) as [z [Z V]].
  destruct (bool1 z Z) as [r ->].
  assert (Reset : rd d (fst (snapshots j)) 2 = value 1 (Z.b2z r)) by exact (eq_trans (A _ _ _ Retire.reset_row) V).
  assert (Base : rd d (fst (snapshots j)) 359802 = value 32 0).
  { apply (compute _ _ H 359802 32 12 1244 (keep 32 (RV.lit 32 0)) _ ltac:(vm_compute;reflexivity)).
    unfold ev,keep,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in Reset.
    rewrite Reset. destruct r;reflexivity. }
  pose proof (transfer _ _ _ _ _ H F J U origin 32 (L 359802 12 1244) 0
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) Base) as X0.
  pose proof (advance _ _ _ _ _ H F J U r Reset) as Step.
  pose proof (Step _ _ checked0 X0) as X1.
  pose proof (Step _ _ checked1 X1) as X2.
  pose proof (Step _ _ checked2 X2) as X3.
  pose proof (Step _ _ checked3 X3) as X4.
  pose proof (Step _ _ checked4 X4) as X5.
  pose proof (Step _ _ checked5 X5) as X6.
  pose proof (Step _ _ checked6 X6) as X7.
  intros i I. rewrite ReadLanes.zero_entry by assumption.
  assert (X : rd f (fst (snapshots (S j))) (ReadLanes.zero i) = value 32 0).
  { destruct i; [exact X0|]. destruct i; [exact X1|]. destruct i; [exact X2|].
    destruct i; [exact X3|]. destruct i; [exact X4|]. destruct i; [exact X5|].
    destruct i; [exact X6|exact X7]. }
  unfold word. rewrite (WbBase.observed_pin _ _ _ _ _ X). reflexivity.
Qed.
End ReadZero.
Print Assumptions ReadZero.zero_after.
