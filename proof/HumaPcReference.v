(* Evaluate actual assignment RHSs of the generated Sv32 RiscvTrans,
   reusing the checker-side assignment projection and bitvector constructor. *)
From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
Require Import RiscvTrans_Circuit.
From Huma Require Import HumaCsrChecker HumaPc HumaPcChecker.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Existing Instance vids.
#[local] Existing Instance vops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.

Definition pc_chunks := [items_147; items_252; items_253; items_254].
Section GeneratedPC.
Context (d : Decls) (f : Funcs) (p : hpath) (st : IFW) (u : NW).
Let rd := wfind d p st u.
Let ev := evalExpr d f p st u.
Hypothesis settled : forall chunk n x e, In chunk pc_chunks ->
  item_at n chunk = Some (net x e) -> rd x = ev e.

Ltac pc_item chunk n :=
  let m := eval cbn [item_at chunk] in (item_at n chunk) in
  lazymatch m with
  | Some (VModuleItemNonPort (VNonPortModuleOrGenerateItem (VModuleOrGenerateItemCommon
    (VModuleCommonItemContAssign (VContAssignNet (VAssignsOne (VAssignO (sv_expr_id ?x) ?e))))))) =>
      rewrite (settled chunk n x e ltac:(unfold pc_chunks; cbn [In]; auto) eq_refl);
      unfold ev; cbn [evalExpr sv_expr_id econs sfbits evalPriLiteral]; fold rd
  end.

Lemma plus_four pc :
  rd w_io_now_pc = bv 32 pc ->
  rd w__T_73 = bv 32 ((pc + 4) mod 2^32).
Proof.
  intro PC. pc_item items_147 61%nat. rewrite PC.
  change (bv 32 (Z.land ((((pc mod 2^32) + 4) mod 2^32) mod 2^32) (Z.ones 32))
          = bv 32 ((pc + 4) mod 2^32)).
  rewrite Z.land_ones by easy. rewrite !Zmod_mod, Zplus_mod_idemp_l. reflexivity.
Qed.

Definition flag b := bv 1 (Z.b2z b).
Definition trap_low t : trsOk Value := Sret (HMapBits (szRange (Build_SZ t 33 false) 31 0)).
Theorem next_pc (irq valid fetched jump : bool) (exc pc handler target trap : Z) :
  rd w_takeInterrupt = flag irq ->
  rd w_io_valid = flag valid ->
  rd w_fetched = flag fetched ->
  rd w__GEN_4573 = flag jump ->
  rd w__T_2647 = bv 16 exc ->
  rd w_io_now_pc = bv 32 pc ->
  rd w__T_3 = bv 32 handler ->
  rd w__GEN_4574 = bv 32 target ->
  rd w__T_2666 = bv 33 trap ->
  rd w_io_next_pc =
    if irq then bv 32 handler else
    if valid then
      if exc mod 2^16 =? 0 then
         if fetched then if jump then bv 32 target else bv 32 ((pc+4) mod 2^32)
         else bv 32 pc
      else trap_low trap
    else bv 32 pc.
Proof.
  intros I V F J E PC H T X.
  pc_item items_254 49%nat. pc_item items_253 56%nat. pc_item items_253 11%nat.
  pc_item items_252 39%nat. pc_item items_252 4%nat. pc_item items_252 3%nat.
  pc_item items_252 2%nat. pc_item items_252 1%nat. pc_item items_252 0%nat.
  rewrite I,V,F,J,E,(plus_four _ PC),PC,H,T,X.
  unfold flag, bv. cbn [sfbits hbits binOpFunc uniOpFunc].
  change (sz_u_or (Build_SZ exc 16 false)) with
    (Build_SZ (Z.b2z (negb (szIsZero (Build_SZ exc 16 false)))) 1 false).
  change (Z.eqb (exc mod 2^16) 0) with (szIsZero (Build_SZ exc 16 false)).
  destruct (szIsZero (Build_SZ exc 16 false)) eqn:EQ;
    destruct irq, valid, fetched, jump; reflexivity.
Qed.
End GeneratedPC.

(* Transparent 33-to-32 exception target truncation and the RV32 N/Z bridge. *)
Lemma trap_low_mod t : trap_low t = bv 32 (t mod 2^32).
Proof.
  change (bv 32 (BitOps.bitSlice (t mod 2^33) 0 32) = bv 32 (t mod 2^32)).
  rewrite BitOps.bitSlice_alt by lia. unfold BitOps.bitSlice'.
  rewrite Z.sub_0_r, Z.pow_0_r, Z.div_1_r.
  rewrite <- !Z.land_ones by lia. rewrite <- Z.land_assoc. reflexivity.
Qed.
Lemma fallthrough_Z pc :
  Z.of_N (add pc 4) = (Z.of_N pc + 4) mod 2^32.
Proof. unfold add, word. now rewrite N2Z.inj_mod, N2Z.inj_add. Qed.

(* Turn the child's mux cut points, not its output, into the reference
   operand of the parent checker. The connection and settling are the
   remaining trace obligations. *)
Definition ref_result irq valid fetched jump exc pc handler target trap :=
  if (irq : bool) then handler else
  if (valid : bool) then
    if exc mod 2^16 =? 0 then
      if (fetched : bool) then if (jump : bool) then target else add pc 4
      else pc
    else word trap
  else pc.

Section Parent.
Context (d : Decls) (f : Funcs) (p : hpath) (st : IFW) (u : NW).
Let rd := wfind d p st u.
Let ev := evalExpr d f p st u.
Hypothesis settled : forall chunk n x e, In chunk pc_chunks ->
  item_at n chunk = Some (net x e) -> rd x = ev e.
Variable s : CheckerWithAction_Verification.Sample.
Hypothesis connected : forall v, rd w_io_next_pc = bv 32 (Z.of_N v) -> ref_pc s v.

Theorem checker_ref_pc irq valid fetched jump exc pc handler target trap :
  rd w_takeInterrupt = flag irq ->
  rd w_io_valid = flag valid ->
  rd w_fetched = flag fetched ->
  rd w__GEN_4573 = flag jump ->
  rd w__T_2647 = bv 16 exc ->
  rd w_io_now_pc = bv 32 (Z.of_N pc) ->
  rd w__T_3 = bv 32 (Z.of_N handler) ->
  rd w__GEN_4574 = bv 32 (Z.of_N target) ->
  rd w__T_2666 = bv 33 (Z.of_N trap) ->
  ref_pc s (ref_result irq valid fetched jump exc pc handler target trap).
Proof.
  intros I V F J E PC H T X. apply connected. unfold rd.
  rewrite (next_pc d f p st u settled _ _ _ _ _ _ _ _ _ I V F J E PC H T X).
  rewrite trap_low_mod, <- fallthrough_Z.
  unfold ref_result. destruct irq, valid, fetched, jump, (exc mod 2^16 =? 0);
    try reflexivity; unfold word; now rewrite N2Z.inj_mod.
Qed.
End Parent.
