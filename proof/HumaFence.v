(* RV32 FENCE, FENCE.I and SFENCE.VMA.  The checker allows a stronger
   order and wider invalidation than requested.  The ROB waits for the
   committed-store count to reach zero before a non-interrupt FENCE
   retires.  This theorem concerns reported actions, not external memory
   visibility.  tlb_mmu_store clears every entry, including global ones. *)
From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaGuard HumaRead.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Existing Instance HumaGuard.native_vids.
#[local] Existing Instance HumaGuard.native_vidops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Opaque observer_decls wfind.

Fixpoint fence_net (items : @VModuleItems nat) (n : nat) : option (nat * @VExpr nat) :=
  match items, n with
  | VModuleItemsCons i _, O | VModuleItemsOne i, O =>
    match i with
    | VModuleItemNonPort (VNonPortModuleOrGenerateItem (VModuleOrGenerateItemCommon
        (VModuleCommonItemContAssign (VContAssignNet (VAssignsOne (VAssignO (VExprId w) e)))))) =>
        Some (w,e)
    | _ => None
    end
  | VModuleItemsCons _ tail, S n' => fence_net tail n'
  | _, _ => None
  end.

Definition fence_settled (s : Sample) items n :=
  match fence_net items n with
  | Some (w,e) => pin s w =
      @evalExpr SZ_sz_ops HumaGuard.native_vids HumaGuard.native_vidops
        (@hmap_array_ops HumaGuard.native_vids)
        observer_decls fmapEmpty nil (fst (sample_state s)) HMapEmpty e
  | _ => False
  end.

Definition full_order (plain : bool) : Z := if plain then 65535 else 0.
Lemma ordered plain requested :
  0 <= requested < 2^16 ->
  (requested <> 0 -> plain = true) ->
  band (bits 16 (full_order plain)) (bits 16 requested) = bits 16 requested.
Proof.
  intros H P.
  destruct (Z.eq_dec requested 0) as [-> | NZ]; [destruct plain; reflexivity|].
  rewrite (P NZ).
  change (bits 16 (Z.land (Z.ones 16) ((requested mod 2^16) mod 2^16)) = bits 16 requested).
  rewrite Z.land_comm, Z.land_ones by lia.
  now rewrite !(Z.mod_small _ _ H).
Qed.

Section Lane.
Context (s : Sample) (valid running : bool)
        (is_fence store_pending exception fence_i sfence : bool)
        (pairs : Z) (ireq treq : bool).
Let plain := is_fence && negb store_pending && negb exception.

(* Wires at a single slot, with the same CPU edge for all captures. *)
Hypotheses
 (V : pin s w_io_instCommit_valid = flag valid)
 (E : pin s w__checkInst_T_4 = flag running)
 (O : pin s w_io_fence_order = bits 16 (full_order plain))
 (I : pin s w_io_fence_instruction = flag fence_i)
 (T : pin s w_io_fence_translation = flag sfence)
 (VA : pin s w_io_fence_allVA = flag sfence)
 (AS : pin s w_io_fence_allASID = flag sfence)
 (RO : pin s w_specCore_io_fence_order = bits 16 pairs)
 (RI : pin s w_specCore_io_fence_instruction = flag ireq)
 (RT : pin s w_specCore_io_fence_translation = flag treq)
 (Size : 0 <= pairs < 2^16)
 (Mask : fence_settled s items_8 37)
 (Gen : fence_settled s items_10 55).

(* Obligations of instruction decoding and the compact ROB single-step
   contract.  The order implication also covers FENCE.TSO and null pairs. *)
Hypotheses
 (normal : valid = true -> running = true -> pairs <> 0 ->
          is_fence = true /\ exception = false)
 (drain : valid = true -> is_fence = true -> exception = false -> store_pending = false)
 (inst : valid = true -> running = true -> ireq = true -> fence_i = true)
 (trans : valid = true -> running = true -> treq = true -> sfence = true).

Lemma order_net : valid = true -> running = true ->
    pin s w__checkInst_T_68 = bits 16 pairs.
Proof.
  intros L R. pose proof Mask as M.
  cbv [fence_settled fence_net items_8] in M.
  cbn [evalExpr CheckerWithAction_Circuit.sv_expr_id] in M.
  change (pin s w__checkInst_T_68 =
    @evalExpr SZ_sz_ops HumaGuard.native_vids HumaGuard.native_vidops
      (@hmap_array_ops HumaGuard.native_vids)
      observer_decls fmapEmpty nil (fst (sample_state s)) HMapEmpty
      (VExprBinOp VBinBAnd (VExprId w_io_fence_order) (VExprId w_specCore_io_fence_order))) in M.
  cbn [evalExpr] in M. unfold pin in M, O, RO |- *. rewrite M,O,RO.
  change (band (bits 16 (full_order plain)) (bits 16 pairs) = bits 16 pairs).
  apply ordered; [exact Size|]. intro NZ. destruct (normal L R NZ) as [F X].
  unfold plain. rewrite F, X, (drain L F X). reflexivity.
Qed.

Lemma translation_net : pin s w__GEN_178 = flag (valid && treq).
Proof.
  pose proof Gen as G.
  cbv [fence_settled fence_net items_10] in G.
  cbn [evalExpr CheckerWithAction_Circuit.sv_expr_id] in G.
  change (pin s w__GEN_178 =
    @evalExpr SZ_sz_ops HumaGuard.native_vids HumaGuard.native_vidops
      (@hmap_array_ops HumaGuard.native_vids)
      observer_decls fmapEmpty nil (fst (sample_state s)) HMapEmpty
      (VExprBinOp VBinBAnd (VExprId w_io_instCommit_valid) (VExprId w_specCore_io_fence_translation))) in G.
  cbn [evalExpr] in G. unfold pin in G,V,RT |- *. rewrite G,V,RT.
  exact (band_flag valid treq).
Qed.

Ltac enter :=
  cbv [HumaGuarded assertion_body monitor_446 nth_error guarded_stmt];
  intros guard value Hg He On;
  cbn [evalExpr sv_expr_id CheckerWithAction_Circuit.sv_expr_id] in Hg, He;
  unfold pin in *.
Ltac active Hg guard On :=
  rewrite V,E in Hg;
  change (band (flag valid) (flag running) = Sret guard) in Hg;
  rewrite band_flag in Hg;
  destruct (proj1 (andb_true_iff _ _) (enabled _ _ Hg On)) as [L R].

Lemma fence_order : HumaGuarded s 12.
Proof.
  enter. active Hg guard On. pose proof (order_net L R) as M. unfold pin in M.
  rewrite M, RO in He. exact (eq_value 16 pairs _ He).
Qed.

Lemma fence_instruction : HumaGuarded s 13.
Proof.
  enter. active Hg guard On. rewrite RI,I in He.
  specialize (inst L R). destruct ireq, fence_i;
    try (injection He as <-; reflexivity).
  discriminate (inst eq_refl).
Qed.

Lemma fence_translation : HumaGuarded s 14.
Proof.
  enter. rewrite V,RT,E in Hg.
  change (band (band (flag valid) (flag treq)) (flag running) = Sret guard) in Hg.
  rewrite !band_flag in Hg. pose proof (enabled _ _ Hg On) as H.
  rewrite !andb_true_iff in H. destruct H as [[L Q] R].
  rewrite T,(trans L R Q) in He. injection He as <-. reflexivity.
Qed.

(* SFENCE.VMA invalidates the entire TLB. The two checks of restricted
   scope therefore hold even if the optional operands are arbitrary.
   Only the successful VerilRocq evaluation of each RHS is needed. *)
Lemma wide_scope x y z :
  zof (binOpFunc VBinBOr (Build_SZ 1 1 false)
    (binOpFunc VBinBAnd x (binOpFunc VBinEq y z))) = 1.
Proof.
  set (width := Z.max (szof x) 1).
  set (n := Z.b2z (szEquiv y z)).
  change (Z.lor (1 mod 2^Z.max 1 width)
    ((Z.land (szNorm x mod 2^width) ((n mod 2) mod 2^width) mod 2^width)
       mod 2^Z.max 1 width) = 1).
  assert (Hw : 1 <= width) by (unfold width; lia).
  assert (H1 : 1 < 2^width) by (apply Z.pow_gt_1; lia).
  rewrite (Z.max_r 1 width Hw).
  assert (Hn : 0 <= n <= 1) by (unfold n; destruct (szEquiv y z); cbn; lia).
  rewrite (Z.mod_small n 2), (Z.mod_small n (2^width)), (Z.mod_small 1 (2^width)) by lia.
  assert (Hu : 0 <= Z.land (szNorm x mod 2^width) n <= 1).
  { destruct (Z.eq_dec n 0) as [-> | N].
    - rewrite Z.land_0_r. lia.
    - replace n with (Z.ones 1) by (change (1 = n); lia).
      rewrite Z.land_ones by lia. change (0 <= (szNorm x mod 2^width) mod 2 <= 1).
      pose proof (Z.mod_pos_bound (szNorm x mod 2^width) 2 ltac:(lia)). lia. }
  destruct (Z.eq_dec (Z.land (szNorm x mod 2^width) n) 0) as [-> | N].
  - rewrite !Z.mod_0_l by lia. reflexivity.
  - replace (Z.land (szNorm x mod 2^width) n) with 1 by lia.
    rewrite !(Z.mod_small 1 (2^width)) by lia. reflexivity.
Qed.


Local Opaque binOpFunc uniOpFunc.
Definition unary (op : VUniOp) (x : trsOk Value) : trsOk Value :=
  match x with
  | Sret v => Sret (HMapBits (uniOpFunc op (hbits v)))
  | Fail e => Fail e
  end.
Definition binary (op : VBinOp) (x y : trsOk Value) : trsOk Value :=
  match x,y with
  | Sret u,Sret v => Sret (HMapBits (binOpFunc op (hbits u) (hbits v)))
  | Fail e,_ | _,Fail e => Fail e
  end.
Definition scope_rhs (a v w : trsOk Value) :=
  binary VBinBOr (flag true)
     (binary VBinBAnd (unary VUniNeg a) (binary VBinEq v w)).
Lemma scope_ok a v w value :
    scope_rhs a v w = Sret value -> zof (hbits value) = 1.
Proof.
  destruct a as [x|e]; [|discriminate].
  destruct v as [y|e]; [|discriminate].
  destruct w as [z|e]; [|discriminate].
  intro H. injection H as <-.
  exact (wide_scope (uniOpFunc VUniNeg (hbits x)) (hbits y) (hbits z)).
Qed.

Ltac global_flush actual all_ref tag tag_ref guard Hg He On :=
  pose proof translation_net as G; unfold pin in G;
  rewrite G,E in Hg;
  change (band (flag (valid && treq)) (flag running) = Sret guard) in Hg;
  rewrite band_flag in Hg; pose proof (enabled _ _ Hg On) as H;
  rewrite !andb_true_iff in H; destruct H as [[L Q] R];
  rewrite actual,(trans L R Q) in He;
  exact (scope_ok (pin s all_ref) (pin s tag) (pin s tag_ref) _ He).

Lemma all_va : HumaGuarded s 15.
Proof.
  enter. global_flush VA w_specCore_io_fence_allVA w_io_fence_vpn w_specCore_io_fence_vpn guard Hg He On.
Qed.
Lemma all_asid : HumaGuarded s 16.
Proof.
  enter. global_flush AS w_specCore_io_fence_allASID w_io_fence_asid w_specCore_io_fence_asid guard Hg He On.
Qed.

Theorem fence_guarded i : (12 <= i <= 16)%nat -> HumaGuarded s i.
Proof.
  intro Hi. assert (i = 12%nat \/ i = 13%nat \/ i = 14%nat \/ i = 15%nat \/ i = 16%nat) by lia.
  destruct H as [-> | [-> | [-> | [-> | ->]]]].
  - exact fence_order.
  - exact fence_instruction.
  - exact fence_translation.
  - exact all_va.
  - exact all_asid.
Qed.
End Lane.

Definition fence_contract (s : Sample) : Prop :=
  exists valid running is_fence pending exception fence_i sfence pairs ireq treq,
    pin s w_io_instCommit_valid = flag valid /\
    pin s w__checkInst_T_4 = flag running /\
    pin s w_io_fence_order =
       bits 16 (full_order (is_fence && negb pending && negb exception)) /\
    pin s w_io_fence_instruction = flag fence_i /\
    pin s w_io_fence_translation = flag sfence /\
    pin s w_io_fence_allVA = flag sfence /\
    pin s w_io_fence_allASID = flag sfence /\
    pin s w_specCore_io_fence_order = bits 16 pairs /\
    pin s w_specCore_io_fence_instruction = flag ireq /\
    pin s w_specCore_io_fence_translation = flag treq /\
    0 <= pairs < 2^16 /\
    fence_settled s items_8 37 /\ fence_settled s items_10 55 /\
    (valid = true -> running = true -> pairs <> 0 ->
       is_fence = true /\ exception = false) /\
    (valid = true -> is_fence = true -> exception = false -> pending = false) /\
    (valid = true -> running = true -> ireq = true -> fence_i = true) /\
    (valid = true -> running = true -> treq = true -> sfence = true).

Theorem fence_guards s i :
  fence_contract s -> (12 <= i <= 16)%nat -> HumaGuarded s i.
Proof.
  intros (v & r & f & p & x & fi & sf & o & a & b & V & R & O & I & T & VA & AS &
          RO & RI & RT & Size & M & G & N & D & F & S).
  exact (fence_guarded s v r f p x fi sf o a b V R O I T VA AS RO RI RT Size M G N D F S i).
Qed.
