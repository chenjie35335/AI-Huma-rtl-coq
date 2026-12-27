(* Extract the actual continuous-assignment RHSs from the generated checker.
   Settling these assignments is a trace obligation, not a predicate that
   assumes successful assertions. *)
From Coq Require Import List ZArith Lia Bool.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaGuard.
Import CheckerWithAction_Circuit.
Local Opaque observer_decls.
From Huma Require Import HumaStore LatestVisibleWrite.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Existing Instance native_vids.
#[local] Existing Instance native_vidops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.

Fixpoint connector_at (items : @VModuleItems nat) (n : nat) : option (nat * @VExpr nat) :=
  match items, n with
  | VModuleItemsCons i _, O | VModuleItemsOne i, O =>
    match i with
    | VModuleItemNonPort (VNonPortModuleOrGenerateItem (VModuleOrGenerateItemCommon
        (VModuleCommonItemContAssign (VContAssignNet (VAssignsOne (VAssignO (VExprId w) e)))))) =>
        Some (w,e)
    | _ => None
    end
  | VModuleItemsCons _ tail, S n' => connector_at tail n'
  | _, _ => None
  end.
Definition read (s : Sample) := wfind observer_decls [] (fst (sample_state s)) HMapEmpty.
Definition eval (s : Sample) := evalExpr observer_decls fmapEmpty [] (fst (sample_state s)) HMapEmpty.
Definition word v width : trsOk State := Sret (HMapBits (Build_SZ v width false)).
Definition settled (s : Sample) n :=
  match connector_at items_10 n with
  | Some (w,e) => read s w = eval s e
  | _ => False
  end.
Definition data_settled s := forall n, (3 <= n <= 10)%nat -> settled s n.

Ltac connector H n E :=
  pose proof (H n ltac:(lia)) as E;
  cbv [settled connector_at items_10 CheckerWithAction_Circuit.sv_expr_id] in E;
  unfold eval, read in E; cbn [evalExpr sf_list_map econs] in E.

Lemma eval_spec_mask s w :
  data_settled s ->
  read s w_specCore_io_mem_write_memWidth = word w 6 ->
  (w = 8 \/ w = 16 \/ w = 32) ->
  read s w_storeDataMask = word (spec_mask w) 64.
Proof.
  intros H W Width. unfold read in W |- *.
  connector H 3%nat C3. connector H 4%nat C4. connector H 5%nat C5.
  connector H 6%nat C6. connector H 7%nat C7.
  rewrite C7, C6, C5, C4, C3, W.
  destruct Width as [-> | [-> | ->]]; reflexivity.
Qed.

Lemma eval_xor s a b :
  data_settled s ->
  read s w_io_mem_write_data = word a 32 ->
  read s w_specCore_io_mem_write_data = word b 32 ->
  0 <= a < 2^32 -> 0 <= b < 2^32 ->
  read s w__T_24 = word (Z.lxor a b) 32.
Proof.
  intros H A B RA RB. unfold read in A, B |- *.
  connector H 8%nat C. rewrite C, A, B.
  change (word (Z.lxor ((a mod 2^32) mod 2^32) ((b mod 2^32) mod 2^32)) 32 = word (Z.lxor a b) 32).
  now rewrite !Z.mod_mod, (Z.mod_small a), (Z.mod_small b) by (assumption || discriminate).
Qed.

(* The unsigned mask helper and boundedness argument are reused from
   verilrocq-lab/verification/nerv/rocq/proofs/{ReferenceStoreData,
   RegisterBitTypes}. Only the current checker AST supplies wire IDs. *)
Lemma mask64_unsigned_value width payload :
  0 <= width <= 64 -> 0 <= payload < 2^width ->
  szUnsigned (szBAnd (szCastV (Build_SZ 64 32 true) (Build_SZ payload width false))
      (Build_SZ (2^64-1) 64 false)) = Build_SZ payload 64 false.
Proof.
  intros Hwidth Hpayload.
  assert (Hcast : szCastV (Build_SZ 64 32 true) (Build_SZ payload width false) =
    Build_SZ payload 64 false).
  {
    unfold szCastV. cbn [zof szof].
    destruct (64 =? width) eqn:E.
    - apply Z.eqb_eq in E as <-. reflexivity.
    - unfold szCast'. cbn [szof snof]. rewrite (proj2 (Z.leb_le _ _) (proj2 Hwidth)).
      change (Build_SZ (payload mod 2^width) 64 false = Build_SZ payload 64 false).
      now rewrite Z.mod_small by exact Hpayload.
  }
  rewrite Hcast.
  assert (Hbound : 0 <= payload < 2 ^ 64).
  { pose proof (Z.pow_le_mono_r 2 width 64 ltac:(lia) (proj2 Hwidth)). lia. }
  assert (Hfull : 0 <= 2 ^ 64 - 1 < 2^64) by (split; [vm_compute; discriminate|lia]).
  change (Build_SZ
    (Z.land ((payload mod 2^64) mod 2^64) (((2^64-1) mod 2^64) mod 2^64)) 64 false =
    Build_SZ payload 64 false).
  rewrite !(Z.mod_small payload _ Hbound), !(Z.mod_small (2^64-1) _ Hfull).
  replace (2^64-1) with (Z.ones 64) by reflexivity.
  now rewrite Z.land_ones by lia; rewrite Z.mod_small by exact Hbound.
Qed.
Lemma bounded_bits_high value width index : 0 <= width ->
  0 <= value < 2^width -> width <= index -> Z.testbit value index = false.
Proof.
  intros WIDTH RANGE INDEX. rewrite <- (Z.mod_small value _ RANGE).
  apply Z.mod_pow2_bits_high; lia.
Qed.

Lemma bitwise_bounded (op : Z -> Z -> Z) (bits_op : bool -> bool -> bool) a b width :
  (forall x y index, Z.testbit (op x y) index = bits_op (Z.testbit x index) (Z.testbit y index)) ->
  bits_op false false = false -> 0 <= width ->
  0 <= a < 2^width -> 0 <= b < 2^width -> 0 <= op a b < 2^width.
Proof.
  intros SPEC ZERO WIDTH A B.
  assert (MOD : (op a b) mod 2^width = op a b).
  { apply Z.bits_inj. intro index. destruct (Z_lt_ge_dec index width) as [LOW|HIGH].
    - rewrite Z.mod_pow2_bits_low by exact LOW. reflexivity.
    - rewrite Z.mod_pow2_bits_high by lia. rewrite SPEC.
      rewrite (bounded_bits_high a width index WIDTH A ltac:(lia)),
        (bounded_bits_high b width index WIDTH B ltac:(lia)). symmetry; exact ZERO. }
  rewrite <- MOD. apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia.
Qed.

Definition cast64 z :=
  szUnsigned (szBAnd (szCastV (Build_SZ 64 32 true) z) (Build_SZ (2^64-1) 64 false)).

Lemma eval_gen161 s x :
  data_settled s -> read s w__T_24 = word x 32 ->
  0 <= x < 2^32 -> read s w__GEN_161 = word x 64.
Proof.
  intros H X R. unfold read in X |- *.
  connector H 9%nat C. rewrite C, X.
  change (Sret (HMapBits (cast64 (szBOr (Build_SZ 0 64 false)
     (szBShl (cast64 (Build_SZ x 32 false)) (Build_SZ 0 32 false))))) = word x 64).
  assert (R64: 0 <= x < 2^64) by (change (0 <= x < 18446744073709551616); lia).
  assert (P: cast64 (Build_SZ x 32 false) = Build_SZ x 64 false)
    by (apply mask64_unsigned_value; lia).
  rewrite P.
  assert (Q: szBOr (Build_SZ 0 64 false)
    (szBShl (Build_SZ x 64 false) (Build_SZ 0 32 false)) = Build_SZ x 64 false).
  { change (Build_SZ (Z.lor 0 (((Z.shiftl (x mod 2^64) 0) mod 2^64) mod 2^64)) 64 false =
        Build_SZ x 64 false).
    rewrite Z.lor_0_l, Z.shiftl_0_r. rewrite !Z.mod_mod by discriminate. rewrite (Z.mod_small _ _ R64). reflexivity. }
  rewrite Q. unfold cast64. rewrite mask64_unsigned_value by lia. reflexivity.
Qed.

Lemma eval_store_compare s w a b :
  data_settled s ->
  read s w_specCore_io_mem_write_memWidth = word w 6 ->
  read s w_io_mem_write_data = word a 32 ->
  read s w_specCore_io_mem_write_data = word b 32 ->
  (w = 8 \/ w = 16 \/ w = 32) ->
  0 <= a < 2^32 -> 0 <= b < 2^32 ->
  read s w__T_25 = word (Z.land (Z.lxor a b) (spec_mask w)) 64.
Proof.
  intros H W A B Width RA RB.
  pose proof (eval_spec_mask s w H W Width) as M.
  pose proof (eval_xor s a b H A B RA RB) as X.
  pose proof (bitwise_bounded Z.lxor xorb a b 32 Z.lxor_spec eq_refl ltac:(lia) RA RB) as R.
  pose proof (eval_gen161 s _ H X R) as E.
  unfold read in M, E |- *. connector H 10%nat C. rewrite C, M, E.
  change (word (Z.land (((Z.lxor a b) mod 2^64) mod 2^64)
      ((spec_mask w mod 2^64) mod 2^64)) 64 = word (Z.land (Z.lxor a b) (spec_mask w)) 64).
  assert (R64: 0 <= Z.lxor a b < 2^64) by (change (0 <= Z.lxor a b < 18446744073709551616); lia).
  assert (M64: 0 <= spec_mask w < 2^64)
    by (destruct Width as [-> | [-> | ->]]; vm_compute; split; congruence).
  rewrite !Z.mod_mod by discriminate. rewrite (Z.mod_small _ _ R64), (Z.mod_small _ _ M64). reflexivity.
Qed.

Lemma equal_wires s l r v w x :
  read s l = word v w -> read s r = word v w ->
  eval s (VExprBinOp VBinEq (VExprId l) (VExprId r)) = Sret x ->
  zof (hbits x) = 1.
Proof.
  intros D S E. unfold read in D,S. unfold eval in E.
  cbn [evalExpr] in E. rewrite D, S in E.
  change (word (Z.b2z ((v mod 2^w) =? (v mod 2^w))) 1 = Sret x) in E.
  rewrite Z.eqb_refl in E. inversion E; reflexivity.
Qed.

Lemma enable_guarded s v :
  read s w_io_mem_write_valid = word v 1 ->
  read s w_specCore_io_mem_write_valid = word v 1 ->
  HumaGuarded s 18.
Proof. intros D S g x _ E _. exact (equal_wires s _ _ _ _ x D S E). Qed.

Lemma address_guarded s a :
  read s w_io_mem_write_addr = word a 32 ->
  read s w_specCore_io_mem_write_addr = word a 32 ->
  HumaGuarded s 21.
Proof. intros D S g x _ E _. exact (equal_wires s _ _ _ _ x D S E). Qed.

Lemma width_guarded s w :
  read s w_io_mem_write_memWidth = word w 6 ->
  read s w_specCore_io_mem_write_memWidth = word w 6 ->
  HumaGuarded s 22.
Proof. intros D S g x _ E _. exact (equal_wires s _ _ _ _ x D S E). Qed.

Lemma data_guarded s :
  read s w__T_25 = word 0 64 -> HumaGuarded s 23.
Proof.
  intros Zero g x _ E _.
  change (eval s (VExprBinOp VBinEq (VExprId w__T_25)
     (VExprPriLiteral (VIntegralHex (Some 64) 0))) = Sret x) in E.
  unfold eval in E. unfold read in Zero. cbn [evalExpr] in E.
  rewrite Zero in E. change (word 1 1 = Sret x) in E. inversion E. reflexivity.
Qed.

Definition gen195 := VExprBinOp VBinBAnd (VExprId w_io_instCommit_valid)
                                     (VExprId w_specCore_io_mem_write_valid).
Lemma gen195_connection s : settled s 59 -> read s w__GEN_195 = eval s gen195.
Proof. exact (fun H => H). Qed.

Lemma disabled_payload s (commit check store : bool) :
  settled s 59 ->
  read s w_io_instCommit_valid = word (Z.b2z commit) 1 ->
  read s w__checkInst_T_4 = word (Z.b2z check) 1 ->
  read s w_specCore_io_mem_write_valid = word (Z.b2z store) 1 ->
  commit && store && check = false ->
  HumaGuarded s 21 /\ HumaGuarded s 22 /\ HumaGuarded s 23.
Proof.
  intros H C K V OffBits. apply gen195_connection in H.
  assert (Z1: eval s (VExprBinOp VBinBAnd gen195 (VExprId w__checkInst_T_4)) = word 0 1).
  { unfold read in C,K,V. unfold eval, gen195. cbn [evalExpr].
    rewrite C, K, V. destruct commit, check, store; try discriminate OffBits; reflexivity. }
  assert (Z2: eval s (VExprBinOp VBinBAnd (VExprId w__GEN_195) (VExprId w__checkInst_T_4)) = word 0 1).
  { unfold eval in H, Z1 |- *. unfold read in H. cbn [evalExpr]. rewrite H. exact Z1. }
  assert (Off: forall e, eval s e = word 0 1 -> forall g,
    eval s e = Sret g -> sz_is_zero (hbits g) = false -> False).
  { intros e Zero g E Active. rewrite Zero in E. inversion E. subst. discriminate Active. }
  split.
  - intros g x G _ Active. exact (False_rect _ (Off _ Z1 g G Active)).
  - split; intros g x G _ Active; exact (False_rect _ (Off _ Z2 g G Active)).
Qed.

Lemma disabled_enable s (commit check : bool) :
  read s w_io_instCommit_valid = word (Z.b2z commit) 1 ->
  read s w__checkInst_T_4 = word (Z.b2z check) 1 ->
  commit && check = false -> HumaGuarded s 18.
Proof.
  intros C K Off g x G _ Active.
  change (eval s (VExprBinOp VBinBAnd (VExprId w_io_instCommit_valid)
          (VExprId w__checkInst_T_4)) = Sret g) in G.
  unfold read in C,K. unfold eval in G. cbn [evalExpr] in G. rewrite C, K in G.
  destruct commit, check; try discriminate Off;
    change (word 0 1 = Sret g) in G; inversion G; subst; discriminate Active.
Qed.

(* Per sampled slot. Constructors expose what a DUT history and the selected
   RiscvTrans action still have to supply. In particular physical address
   correspondence is a translation obligation, not inferred from the VA. *)
Inductive store_contract (s : Sample) : Prop :=
| ReportStore wb p earlier q r flag newer ds older data rs2 f pa :
    data_settled s ->
    prefix_ok wb p earlier = true ->
    q = cursor p earlier -> wb q = true ->
    replay 0 (data_step q r flag) (newer ++ ds :: older) data ->
    Forall (fun cycle => sd_port q r flag cycle = None) newer ->
    sd_port q r flag ds = Some rs2 ->
    0 <= rs2 < 2^32 -> aligned f (pa mod 4) ->
    read s w_io_mem_write_valid =
      word (Z.b2z (store_valid wb p earlier (Lane true 6 0 q) false false false false)) 1 ->
    read s w_io_mem_write_addr = word pa 32 ->
    read s w_io_mem_write_memWidth = word (width f) 6 ->
    read s w_io_mem_write_data = word data 32 ->
    read s w_specCore_io_mem_write_valid = word 1 1 ->
    read s w_specCore_io_mem_write_addr = word pa 32 ->
    read s w_specCore_io_mem_write_memWidth = word (8 * 2^f) 6 ->
    read s w_specCore_io_mem_write_data = word (Z.land rs2 (spec_mask (8 * 2^f))) 32 ->
    store_contract s
| NoStore wb p earlier l flush sup sc pass commit check :
    settled s 59 ->
    read s w_io_instCommit_valid = word (Z.b2z commit) 1 ->
    read s w__checkInst_T_4 = word (Z.b2z check) 1 ->
    (flush = true \/ is_store l = false) ->
    read s w_io_mem_write_valid = word (Z.b2z (store_valid wb p earlier l flush sup sc pass)) 1 ->
    read s w_specCore_io_mem_write_valid = word 0 1 ->
    store_contract s
| IdleStore commit check store :
    settled s 59 ->
    read s w_io_instCommit_valid = word (Z.b2z commit) 1 ->
    read s w__checkInst_T_4 = word (Z.b2z check) 1 ->
    read s w_specCore_io_mem_write_valid = word (Z.b2z store) 1 ->
    commit && check = false ->
    store_contract s.

Lemma mask_bound32 w :
  w = 8 \/ w = 16 \/ w = 32 -> 0 <= spec_mask w < 2^32.
Proof. intros [-> | [-> | ->]]; vm_compute; split; congruence. Qed.

Theorem store_guarded s : store_contract s ->
  HumaGuarded s 18 /\ HumaGuarded s 21 /\ HumaGuarded s 22 /\ HumaGuarded s 23.
Proof.
  intros [wb p earlier q r flag newer ds older data rs2 f pa
          H Prefix Ptr Ready Run Quiet Final Range A Dv Da Dw Dd Sv Sa Sw Sd
         |wb p earlier l flush sup sc pass commit check H C K Off Dv Sv
         |commit check store H C K Sv Off].
  - destruct (ordinary_store_action wb p earlier q r flag newer ds older data rs2 f
       (pa mod 4) Prefix Ptr Ready Run Quiet Final A) as [En [Width [_ [_ [Compare _]]]]].
    rewrite En in Dv. rewrite Width in Dw.
    split; [exact (enable_guarded s 1 Dv Sv)|].
    split; [exact (address_guarded s pa Da Sa)|].
    split; [exact (width_guarded s _ Dw Sw)|].
    apply data_guarded.
    assert (Widths: 8 * 2^f = 8 \/ 8 * 2^f = 16 \/ 8 * 2^f = 32).
    { destruct A as [[-> _]|[[-> _]|[-> _]]]; [left|right;left|right;right]; reflexivity. }
    assert (Drange: 0 <= data < 2^32).
    { rewrite (captured_operand _ _ _ _ _ _ _ _ Run Quiet Final). exact Range. }
    pose proof (bitwise_bounded Z.land andb _ _ 32 Z.land_spec eq_refl ltac:(lia)
                  Range (mask_bound32 _ Widths)) as Srange.
    rewrite (eval_store_compare _ _ _ _ H Sw Dd Sd Widths Drange Srange), Compare.
    reflexivity.
  - assert (OffD: store_valid wb p earlier l flush sup sc pass = false).
    { destruct Off as [->|Other]; [apply store_flush|now apply no_store_action]. }
    rewrite OffD in Dv. split.
    + exact (enable_guarded s 0 Dv Sv).
    + apply (disabled_payload _ commit check false H C K Sv). destruct commit; reflexivity.
  - split.
    + exact (disabled_enable _ _ _ C K Off).
    + apply (disabled_payload _ commit check store H C K Sv).
      destruct commit, check, store; try discriminate Off; reflexivity.
Qed.
Print Assumptions store_guarded.
