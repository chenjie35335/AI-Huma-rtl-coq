(* Interrupt cone of the generated Sv32 RiscvTrans. Stability is required
   only for assignments 11 through 35 of items_127. No assumption is
   imposed on irq or its cause except for these actual wire equations. *)
From Coq Require Import List ZArith Bool PeanoNat Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
Require Import RiscvTrans_Circuit.
From Huma Require Import HumaCsr.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Instance vids : vid_t_c := {| vid_t := nat |}.
#[local] Instance vops : vid_ops := {| vid_eq_dec := Nat.eq_dec |}.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Fixpoint item_at (n : nat) (xs : @VModuleItems nat) : option (@VModuleItem nat) :=
  match n, xs with
  | O, VModuleItemsOne i | O, VModuleItemsCons i _ => Some i
  | S k, VModuleItemsCons _ ys => item_at k ys
  | _, _ => None
  end.
Definition net (x : nat) (e : @VExpr nat) : @VModuleItem nat :=
  VModuleItemNonPort (VNonPortModuleOrGenerateItem (VModuleOrGenerateItemCommon
    (VModuleCommonItemContAssign (VContAssignNet (VAssignsOne (VAssignO (VExprId x) e)))))).
Definition bv (width value : Z) : trsOk Value :=
  Sret (HMapBits {|zof:=value; szof:=width; snof:=false|}).
Section Irq.
Context (decls : Decls) (fs : Funcs) (pos : hpath) (iw : IFW) (updates : NW).
Let rd := wfind decls pos iw updates.
Let ev := evalExpr decls fs pos iw updates.
Hypothesis settled : forall n x e,
  (11 <= n <= 35)%nat -> item_at n items_127 = Some (net x e) -> rd x = ev e.

Ltac use_item n :=
  let m := eval cbn [item_at items_127] in (item_at n items_127) in
  lazymatch m with
  | Some (VModuleItemNonPort (VNonPortModuleOrGenerateItem (VModuleOrGenerateItemCommon
    (VModuleCommonItemContAssign (VContAssignNet (VAssignsOne (VAssignO (sv_expr_id ?x) ?e))))))) =>
      rewrite (settled n x e ltac:(lia) eq_refl); unfold ev; cbn [evalExpr sv_expr_id econs sfbits evalPriLiteral]; fold rd
  end.
Lemma software (mip : Z) :
  rd w_io_now_privilege_csr_mip = bv 32 mip ->
  rd w_irq_enabled_software = bv 32 (Z.land mip 0x222).
Proof.
  intros H. use_item 13%nat. rewrite H. change (bv 32 (Z.land ((mip mod 2^32) mod 2^32) 0x222) = bv 32 (Z.land mip 0x222)).
  rewrite Zmod_mod, <- Z.land_ones by easy. rewrite <- Z.land_assoc. reflexivity.
Qed.
Lemma lines (irq : Z) :
  rd w_io_irqLines = bv 12 irq ->
  rd w__irq_enabled_T = bv 12 (Z.land irq 0xa88).
Proof.
  intros H. use_item 14%nat. rewrite H.
  change (bv 12 (Z.land ((irq mod 2^12) mod 2^12) 0xa88) = bv 12 (Z.land irq 0xa88)).
  rewrite Zmod_mod, <- Z.land_ones by easy. rewrite <- Z.land_assoc. reflexivity.
Qed.

Lemma expand_lines (irq : Z) :
  rd w_io_irqLines = bv 12 irq ->
  rd w__GEN_17773 = bv 32 (Z.land irq 0xa88).
Proof.
  intros H. use_item 15%nat.
  rewrite (lines _ H). cbn [bv sfbits].
  set (v := Z.land irq 0xa88).
  change (bv 32 (Z.land
    ((Z.lor 0 ((Z.shiftl
      ((Z.land (((v mod 2^12) mod 2^32) mod 2^32) (Z.ones 32)) mod 2^32)
      0 mod 2^32) mod 2^32) mod 2^32) mod 2^32) (Z.ones 32)) = bv 32 v).
  rewrite Z.lor_0_l, Z.shiftl_0_r.
  repeat rewrite Z.land_ones by easy.
  repeat rewrite Zmod_mod.
  unfold v. repeat rewrite <- Z.land_ones by easy.
  rewrite <- !Z.land_assoc. reflexivity.
Qed.

Lemma pending_from_dut q :
  rd w_io_now_privilege_csr_mip = bv 32 (Z.land q 0x222) ->
  rd w_io_irqLines = bv 12 (Z.land q 0x888) ->
  rd w__irq_enabled_T_1 = bv 32 (Z.land q 0xaaa).
Proof.
  intros Hm Hl. use_item 16%nat.
  rewrite (software _ Hm), (expand_lines _ Hl).
  change (bv 32 (Z.lor
      (((Z.land (Z.land q 0x222) 0x222) mod 2^32) mod 2^32)
      (((Z.land (Z.land q 0x888) 0xa88) mod 2^32) mod 2^32)) =
      bv 32 (Z.land q 0xaaa)).
  rewrite !Zmod_mod, <- !Z.land_ones by easy.
  rewrite <- !Z.land_assoc, <- Z.land_lor_distr_r. reflexivity.
Qed.

Theorem enabled_from_dut q mie :
  rd w_io_now_privilege_csr_mip = bv 32 (Z.land q 0x222) ->
  rd w_io_irqLines = bv 12 (Z.land q 0x888) ->
  rd w_io_now_privilege_csr_mie = bv 32 mie ->
  rd w_irq_enabled = bv 32 (Z.land (Z.land q mie) 0xaaa).
Proof.
  intros Hm Hl He. use_item 17%nat.
  rewrite (pending_from_dut _ Hm Hl), He.
  change (bv 32 (Z.land
      (((Z.land q 0xaaa) mod 2^32) mod 2^32)
      ((mie mod 2^32) mod 2^32)) =
      bv 32 (Z.land (Z.land q mie) 0xaaa)).
  rewrite !Zmod_mod, <- !Z.land_ones by easy.
  rewrite <- !Z.land_assoc, (Z.land_comm (Z.ones 32) (Z.land mie (Z.ones 32))).
  rewrite <- !Z.land_assoc, (Z.land_assoc 0xaaa mie), (Z.land_comm 0xaaa mie),
      <- !Z.land_assoc. reflexivity.
Qed.
Definition candidate_bit (v i : Z) := Z.testbit (v mod 2^32) i.
Definition priority (v : Z) :=
  if candidate_bit v 11 then 11 else if candidate_bit v 3 then 3
  else if candidate_bit v 7 then 7 else if candidate_bit v 9 then 9
  else if candidate_bit v 1 then 1 else if candidate_bit v 5 then 5 else 0.
Lemma selected_zero v i :
  sz_is_zero (sz_select (Build_SZ v 32 false) i) = negb (candidate_bit v i).
Proof.
  change (Z.eqb (Z.b2z (candidate_bit v i) mod 2) 0 = negb (candidate_bit v i)).
  destruct (candidate_bit v i); reflexivity.
Qed.
Lemma select_irq (v : Z) :
  rd w_irq_candidates = bv 32 v ->
  rd w_irq = bv 4 (priority v).
Proof.
  intros V.
  use_item 35%nat. use_item 34%nat. use_item 33%nat.
  use_item 32%nat. use_item 31%nat. use_item 30%nat.
  rewrite V.
  cbn [bv sfbits hbits hselect].
  rewrite !selected_zero.
  unfold priority.
  repeat match goal with
  | |- context [candidate_bit v (sz_norm (Build_SZ ?i _ _))] =>
      change (sz_norm (Build_SZ i sz_int32 true)) with i
  end.
  destruct (candidate_bit v 11); [reflexivity|].
  destruct (candidate_bit v 3); [reflexivity|].
  destruct (candidate_bit v 7); [reflexivity|].
  destruct (candidate_bit v 9); [reflexivity|].
  destruct (candidate_bit v 1); [reflexivity|].
  destruct (candidate_bit v 5); reflexivity.
Qed.
Definition source_m (v : Z) := sources (candidate_bit v 3) (candidate_bit v 7) (candidate_bit v 11).
Definition source_s (v : Z) := sources (candidate_bit v 1) (candidate_bit v 5) (candidate_bit v 9).
Definition empty := sources false false false.
Lemma select_candidates (m s : Z) :
  rd w_irq_machine = bv 32 m ->
  rd w_irq_supervisor = bv 32 s ->
  rd w_irq_candidates = bv 32 (if Z.eqb (m mod 2^32) 0 then s else m).
Proof.
  intros M S. use_item 29%nat. rewrite M, S.
  cbn [bv sfbits hbits].
  change (Sret (if Z.eqb (Z.b2z (negb (Z.eqb (m mod 2^32) 0)) mod 2) 0
    then HMapBits (Build_SZ s 32 false) else HMapBits (Build_SZ m 32 false)) =
    bv 32 (if Z.eqb (m mod 2^32) 0 then s else m)).
  destruct (Z.eqb (m mod 2^32) 0); reflexivity.
Qed.

Lemma priority_code v :
  priority v = Z.of_N (event_code (spec_irq (source_m v) (source_s v) empty)).
Proof.
  unfold priority, source_m, source_s, spec_irq. cbn [sw ex ti].
  destruct (candidate_bit v 11); [reflexivity|].
  destruct (candidate_bit v 3); [reflexivity|].
  destruct (candidate_bit v 7); [reflexivity|].
  destruct (candidate_bit v 9); [reflexivity|].
  destruct (candidate_bit v 1); [reflexivity|].
  destruct (candidate_bit v 5); reflexivity.
Qed.

Lemma winner_code m u d :
  event_code (spec_irq m u d) =
    if any m || any u
    then event_code (spec_irq m u empty)
    else event_code (spec_irq empty d empty).
Proof.
  destruct m as [[] [] []]; try reflexivity;
    destruct u as [[] [] []]; try reflexivity;
    destruct d as [[] [] []]; reflexivity.
Qed.

Theorem classified_irq m s :
  rd w_irq_machine = bv 32 m ->
  rd w_irq_supervisor = bv 32 s ->
  source_m s = empty ->
  Z.eqb (m mod 2^32) 0 = negb (any (source_m m) || any (source_s m)) ->
  rd w_irq = bv 4 (Z.of_N (event_code (spec_irq (source_m m) (source_s m) (source_s s)))).
Proof.
  intros M S NoM Present.
  rewrite (select_irq _ (select_candidates _ _ M S)), Present, winner_code.
  destruct (any (source_m m) || any (source_s m))%bool;
    cbn [negb]; rewrite priority_code; [reflexivity|now rewrite NoM].
Qed.

Lemma machine_presence m :
  Z.land m 0xaaa = m ->
  Z.eqb (m mod 2^32) 0 = negb (any (source_m m) || any (source_s m)).
Proof.
  intro Mask. unfold any, source_m, source_s, candidate_bit. cbn [sw ti ex].
  destruct (Z.eqb (m mod 2^32) 0) eqn:E.
  - apply Z.eqb_eq in E. now rewrite E.
  - apply Z.eqb_neq in E. symmetry. apply negb_false_iff.
    apply not_false_is_true. intro F. apply E.
    repeat rewrite Bool.orb_false_iff in F.
    apply Z.bits_inj. intro i. rewrite Z.bits_0.
    destruct (Z_lt_ge_dec i 0); [apply Z.testbit_neg_r; assumption|].
    destruct (Z_lt_ge_dec 11 i).
    + rewrite <- Mask, <- Z.land_ones by lia.
      rewrite !Z.land_spec, (Z.bits_above_log2 0xaaa i) by (simpl; lia).
      now rewrite Bool.andb_false_r.
    + assert (i = 1 \/ i = 3 \/ i = 5 \/ i = 7 \/ i = 9 \/ i = 11 \/
              i = 0 \/ i = 2 \/ i = 4 \/ i = 6 \/ i = 8 \/ i = 10) by lia.
      destruct H as [->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]]];
        try tauto; rewrite <- Mask, Z.mod_pow2_bits_low by lia; rewrite Z.land_spec;
        apply Bool.andb_false_r.
Qed.

Definition band (x y : Z) :=
  Z.land ((x mod 2^32) mod 2^32) ((y mod 2^32) mod 2^32).
Definition gate32 (en : bool) (v : Z) := if en then v else 0.
Definition inv32 (v : Z) := 2^32 - 1 - v.

Lemma arbitration e d enM enS :
  rd w_irq_enabled = bv 32 e ->
  rd w_io_now_privilege_csr_mideleg = bv 32 d ->
  rd w_irq_allowM = bv 1 (Z.b2z enM) ->
  rd w_irq_allowS = bv 1 (Z.b2z enS) ->
  rd w_irq_machine = bv 32 (gate32 enM (band e (inv32 (Z.land d 0x222)))) /\
  rd w_irq_supervisor = bv 32 (gate32 enS (band e (Z.land d 0x222))).
Proof.
  intros E D M S.
  assert (Del : rd w_irq_delegated = bv 32 (Z.land d 0x222)).
  { use_item 18%nat. rewrite D.
    change (bv 32 (Z.land ((d mod 2^32) mod 2^32) 0x222) = bv 32 (Z.land d 0x222)).
    rewrite Zmod_mod, <- Z.land_ones by easy. rewrite <- Z.land_assoc. reflexivity. }
  assert (Inv : rd w__irq_machine_T = bv 32 (inv32 (Z.land d 0x222))).
  { use_item 19%nat. rewrite Del. reflexivity. }
  split.
  - use_item 21%nat. rewrite M. destruct enM; cbn [bv sfbits].
    all: (use_item 20%nat; rewrite E, Inv; reflexivity).
  - use_item 28%nat. rewrite S. destruct enS; cbn [bv sfbits].
    all: (use_item 27%nat; rewrite E, Del; reflexivity).
Qed.

Lemma band_mask e d en :
  Z.land e 0xaaa = e ->
  Z.land (gate32 en (band e d)) 0xaaa = gate32 en (band e d).
Proof.
  intro E. destruct en; [|reflexivity]. unfold gate32, band.
  rewrite !Zmod_mod, <- !Z.land_ones by easy.
  rewrite (Z.land_comm _ 0xaaa), !Z.land_assoc, (Z.land_comm 0xaaa e), E. reflexivity.
Qed.

Lemma band_bit e d en i : i < 32 ->
  candidate_bit (gate32 en (band e d)) i =
  (en && Z.testbit e i && Z.testbit d i)%bool.
Proof.
  intro Hi. destruct en.
  - unfold candidate_bit, gate32, band.
    rewrite Z.mod_pow2_bits_low, Z.land_spec, !Z.mod_pow2_bits_low by assumption.
    reflexivity.
  - unfold candidate_bit, gate32. rewrite Z.mod_0_l, Z.bits_0 by discriminate. reflexivity.
Qed.

Lemma inv_bit d i : 0 <= i < 32 ->
  Z.testbit (inv32 d) i = negb (Z.testbit d i).
Proof.
  intro H. rewrite <- Z.mod_pow2_bits_low with (n:=32) by lia.
  replace (inv32 d) with (Z.lnot d + 1 * 2^32) by (unfold inv32, Z.lnot; lia).
  rewrite Z.mod_add, Z.mod_pow2_bits_low, Z.lnot_spec by lia. reflexivity.
Qed.

Lemma decode_machine e d en :
  let m := gate32 en (band e (inv32 (Z.land d 0x222))) in
  source_m m = gate en (source_m e) /\
  source_s m = gate en (split (source_s e) (source_s d) false).
Proof.
  cbn zeta. unfold source_m, source_s, gate, split. cbn [sw ti ex].
  rewrite !band_bit, !inv_bit, !Z.land_spec by lia.
  unfold candidate_bit. rewrite !Z.mod_pow2_bits_low by lia.
  split; f_equal; destruct en; try reflexivity;
    repeat match goal with
    | |- context [Z.testbit d ?i] => destruct (Z.testbit d i)
    | |- context [Z.testbit e ?i] => destruct (Z.testbit e i)
    end; reflexivity.
Qed.

Lemma decode_supervisor e d en :
  let s := gate32 en (band e (Z.land d 0x222)) in
  source_m s = empty /\
  source_s s = gate en (split (source_s e) (source_s d) true).
Proof.
  cbn zeta. unfold source_m, source_s, gate, split, empty. cbn [sw ti ex].
  rewrite !band_bit, !Z.land_spec by lia.
  unfold candidate_bit. rewrite !Z.mod_pow2_bits_low by lia.
  split; f_equal; destruct en; try reflexivity;
    repeat match goal with
    | |- context [Z.testbit d ?i] => destruct (Z.testbit d i)
    | |- context [Z.testbit e ?i] => destruct (Z.testbit e i)
    end; reflexivity.
Qed.

Theorem generated_irq q mie d enM enS :
  rd w_io_now_privilege_csr_mip = bv 32 (Z.land q 0x222) ->
  rd w_io_irqLines = bv 12 (Z.land q 0x888) ->
  rd w_io_now_privilege_csr_mie = bv 32 mie ->
  rd w_io_now_privilege_csr_mideleg = bv 32 d ->
  rd w_irq_allowM = bv 1 (Z.b2z enM) ->
  rd w_irq_allowS = bv 1 (Z.b2z enS) ->
  let e := Z.land (Z.land q mie) 0xaaa in
  let mg := gate enM (source_m e) in
  let u := gate enM (split (source_s e) (source_s d) false) in
  let dg := gate enS (split (source_s e) (source_s d) true) in
  rd w_irq = bv 4 (Z.of_N (event_code (spec_irq mg u dg))).
Proof.
  intros P L E D M S e mg u dg.
  destruct (arbitration _ _ _ _ (enabled_from_dut _ _ P L E) D M S) as [A B].
  fold e in A, B.
  destruct (decode_machine e d enM) as [Am As].
  destruct (decode_supervisor e d enS) as [Bm Bs].
  pose proof (classified_irq _ _ A B Bm
    (machine_presence _ (band_mask e _ _ ltac:(unfold e; rewrite <- Z.land_assoc; reflexivity)))) as H.
  now rewrite Am, As, Bs in H.
Qed.
Definition global_m (mode status : Z) :=
  (negb (Z.eqb mode 3) || candidate_bit status 3)%bool.
Definition global_s (mode status : Z) :=
  (Z.eqb mode 0 || (Z.eqb mode 1 && candidate_bit status 1))%bool.

Lemma gates mode status :
  0 <= mode < 4 ->
  rd w_io_now_privilege_mode = bv 2 mode ->
  rd w_io_now_privilege_csr_mstatus = bv 32 status ->
  rd w_irq_allowM = bv 1 (Z.b2z (global_m mode status)) /\
  rd w_irq_allowS = bv 1 (Z.b2z (global_s mode status)).
Proof.
  intros Bound P St.
  assert (M : rd w_irq_status_mie = bv 1 (Z.b2z (candidate_bit status 3))).
  { use_item 11%nat. rewrite St. reflexivity. }
  assert (S : rd w_irq_status_sie = bv 1 (Z.b2z (candidate_bit status 1))).
  { use_item 24%nat. rewrite St. reflexivity. }
  assert (Cases : mode = 0 \/ mode = 1 \/ mode = 2 \/ mode = 3) by lia.
  split.
  - use_item 12%nat. rewrite M, P.
    unfold global_m. destruct Cases as [->|[->|[->| ->]]];
      destruct (candidate_bit status 3); reflexivity.
  - use_item 26%nat. use_item 25%nat. rewrite S, P.
    unfold global_s. destruct Cases as [->|[->|[->| ->]]];
      destruct (candidate_bit status 1); reflexivity.
Qed.

Lemma global_enable mode status :
  global_s mode status = true -> global_m mode status = true.
Proof.
  unfold global_s, global_m. intros H.
  destruct (Z.eqb mode 3) eqn:E; [|reflexivity].
  apply Z.eqb_eq in E. subst mode. discriminate.
Qed.

Theorem irq_code_match q mie d mode status :
  0 <= mode < 4 ->
  rd w_io_now_privilege_mode = bv 2 mode ->
  rd w_io_now_privilege_csr_mstatus = bv 32 status ->
  rd w_io_now_privilege_csr_mip = bv 32 (Z.land q 0x222) ->
  rd w_io_irqLines = bv 12 (Z.land q 0x888) ->
  rd w_io_now_privilege_csr_mie = bv 32 mie ->
  rd w_io_now_privilege_csr_mideleg = bv 32 d ->
  let e := Z.land (Z.land q mie) 0xaaa in
  let mg := gate (global_m mode status) (source_m e) in
  let sg := gate (global_s mode status) (source_s e) in
  let u := gate (global_m mode status) (split (source_s e) (source_s d) false) in
  irq_domain mg u sg = true ->
  rd w_irq = bv 4 (Z.of_N (event_code (dut_irq mg sg))).
Proof.
  intros Bound P St Q L E D e mg sg u Domain.
  destruct (gates _ _ Bound P St) as [M S].
  pose proof (generated_irq _ _ _ _ _ Q L E D M S) as G.
  unfold mg, sg.
  rewrite (proj2 (irq_agreement (source_m e) (source_s e) (source_s d) _ _
    (global_enable mode status)) Domain). exact G.
Qed.
End Irq.
Print Assumptions irq_code_match.
