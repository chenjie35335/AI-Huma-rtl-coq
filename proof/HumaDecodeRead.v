(* Reference decode: the read-enable ORs and address priority muxes have
   the same selectors. Follow both expressions together. No mutual
   exclusion, opcode classification or one-hot hypothesis is needed. *)
From Coq Require Import List ZArith Bool PeanoNat.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
Require Import RiscvTrans_Circuit.
From Huma Require Import HumaCsrChecker.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Existing Instance HumaCsrChecker.vids.
#[local] Existing Instance HumaCsrChecker.vops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.

Definition active (x : trsOk Value) : bool :=
  match x with
  | Sret v => negb (sz_is_zero (hbits v))
  | Fail _ => false
  end.

Lemma or_zero (x y : SZ) :
  sz_is_zero x = true -> sz_is_zero y = true ->
  sz_is_zero (binOpFunc VBinBOr x y) = true.
Proof.
  change (szIsZero x = true -> szIsZero y = true -> szIsZero (szBOr x y) = true).
  unfold szIsZero, szBOr. rewrite !Z.eqb_eq. intros X Y. rewrite X,Y.
  unfold szNorm, szNormZ. cbn [snof zof szof]. now rewrite !Zmod_0_l.
Qed.

Lemma and_zero (x y : SZ) :
  sz_is_zero x = true \/ sz_is_zero y = true ->
  sz_is_zero (binOpFunc VBinBAnd x y) = true.
Proof.
  change (szIsZero x = true \/ szIsZero y = true -> szIsZero (szBAnd x y) = true).
  unfold szIsZero, szBAnd. rewrite !Z.eqb_eq.
  unfold szNorm at 3. cbn [snof]. unfold szNormZ. cbn [zof szof].
  intros [X | Y].
  - now rewrite X, Zmod_0_l.
  - now rewrite Y, Zmod_0_l, Z.land_0_r, Zmod_0_l.
Qed.

Section Decode.
Context (decls : Decls) (fs : Funcs) (pos : hpath) (iw : IFW) (updates : NW).
Let rd := wfind decls pos iw updates.
Let ev := evalExpr decls fs pos iw updates.

Definition routes (src g a : @VExpr nat) : Prop :=
  active (ev g) = true -> forall v, ev a = Sret v -> ev src = Sret v.

Lemma mux_hit c t f v : active (ev c) = true ->
  ev (VExprCond c t f) = Sret v -> ev t = Sret v.
Proof.
  unfold ev. cbn [evalExpr]. destruct (evalExpr decls fs pos iw updates c) as [x|]; [|discriminate].
  cbn [active sfbits]. rewrite negb_true_iff. intros ->.
  destruct (evalExpr decls fs pos iw updates f); [|discriminate].
  destruct (evalExpr decls fs pos iw updates t); easy.
Qed.

Lemma mux_miss c t f v : active (ev c) = false ->
  ev (VExprCond c t f) = Sret v -> ev f = Sret v.
Proof.
  unfold ev. cbn [evalExpr]. destruct (evalExpr decls fs pos iw updates c) as [x|]; [|discriminate].
  cbn [active sfbits]. rewrite negb_false_iff. intros ->.
  destruct (evalExpr decls fs pos iw updates f); [|discriminate].
  destruct (evalExpr decls fs pos iw updates t); easy.
Qed.

Lemma mux_active c t f :
  active (ev (VExprCond c t f)) = true ->
  if active (ev c) then active (ev t) = true else active (ev f) = true.
Proof.
  destruct (ev (VExprCond c t f)) as [v|] eqn:E; [|discriminate].
  destruct (active (ev c)) eqn:C.
  - now rewrite (mux_hit _ _ _ _ C E).
  - now rewrite (mux_miss _ _ _ _ C E).
Qed.

Lemma route_mux src c t f a b : routes src t a -> routes src f b ->
  routes src (VExprCond c t f) (VExprCond c a b).
Proof.
  intros T F H v E. apply mux_active in H.
  destruct (active (ev c)) eqn:C.
  - exact (T H v (mux_hit _ _ _ _ C E)).
  - exact (F H v (mux_miss _ _ _ _ C E)).
Qed.

Lemma route_last src c f : routes src c (VExprCond c src f).
Proof. intros H v E. exact (mux_hit _ _ _ _ H E). Qed.

Lemma route_or src c g a : routes src g a ->
  routes src (VExprBinOp VBinBOr c g) (VExprCond c src a).
Proof.
  intros R H v E. destruct (active (ev c)) eqn:C.
  - exact (mux_hit _ _ _ _ C E).
  - apply R; [|exact (mux_miss _ _ _ _ C E)].
    unfold ev in *. cbn [evalExpr] in H.
    destruct (evalExpr decls fs pos iw updates c) as [x|]; [|discriminate].
    destruct (evalExpr decls fs pos iw updates g) as [y|]; [|discriminate].
    cbn [active sfbits hbits] in *. apply negb_false_iff in C.
    destruct (sz_is_zero (hbits y)) eqn:Y; [|reflexivity].
    now rewrite (or_zero _ _ C Y) in H.
Qed.

Lemma route_and src c g a f : routes src g a ->
  routes src (VExprBinOp VBinBAnd c g) (VExprCond c a f).
Proof.
  intros R H v E.
  assert (P : active (ev c) = true /\ active (ev g) = true).
  { unfold ev in *. cbn [evalExpr] in H.
    destruct (evalExpr decls fs pos iw updates c) as [x|]; [|discriminate].
    destruct (evalExpr decls fs pos iw updates g) as [y|]; [|discriminate].
    cbn [active sfbits hbits] in *.
    destruct (sz_is_zero (hbits x)) eqn:X.
    - now rewrite (and_zero _ _ (or_introl X)) in H.
    - destruct (sz_is_zero (hbits y)) eqn:Y; [|easy].
      now rewrite (and_zero _ _ (or_intror Y)) in H. }
  exact (R (proj2 P) v (mux_hit _ _ _ _ (proj1 P) E)).
Qed.

(* Use the exact block sequence passed to join_items in this translation. *)
Definition blocks : list (@VModuleItems nat) :=
  ltac:(let xs := eval unfold generated_items in generated_items in
        lazymatch xs with
        | fold_right join_items ?last ?prefix => exact (prefix ++ [last])
        end).

Definition decode_settled :=
  forall b n x e, item_at n (nth b blocks items_0) = Some (net x e) ->
    rd x = ev e.

Hypothesis settled : decode_settled.

Lemma route_addr src g a e :
  rd a = ev e -> routes src g e -> routes src g (VExprId a).
Proof.
  intros E R H v A. change (rd a = Sret v) in A. rewrite E in A. exact (R H v A).
Qed.
Lemma route_gate src g a e :
  rd g = ev e -> routes src e a -> routes src (VExprId g) a.
Proof.
  intros E R H. change (active (rd g) = true) in H. rewrite E in H. exact (R H).
Qed.

Ltac decode_wire rule b i :=
  let block := eval cbv [nth blocks app] in (nth b blocks items_0) in
  let item := eval cbv [item_at block] in (item_at i block) in
  lazymatch item with
  | Some (VModuleItemNonPort (VNonPortModuleOrGenerateItem (VModuleOrGenerateItemCommon
    (VModuleCommonItemContAssign (VContAssignNet (VAssignsOne (VAssignO (sv_expr_id ?x) ?e))))))) =>
      eapply rule; [exact (settled b i x e eq_refl)|]
  end.
Local Open Scope nat_scope.
Ltac gate b i := decode_wire route_gate b i.
Ltac addr b i := decode_wire route_addr b i.
Ltac hit b i := addr b i; apply route_or.

Lemma rs1_low : routes (VExprId w_rs1) (VExprId w__GEN_3253) (VExprId w__GEN_3254).
Proof.
  gate 189 10.
  hit 189 11. hit 187 36. hit 185 62. hit 184 24. hit 182 50.
  hit 181 11. hit 179 37. hit 178 0. hit 176 27. hit 174 54.
  hit 173 16. hit 171 43. hit 170 6. hit 168 33. hit 166 59.
  hit 165 20. hit 164 16. hit 164 12. hit 164 8. hit 163 35.
  hit 161 28. hit 159 21. hit 157 14. hit 155 4. hit 153 17.
  hit 153 6. hit 152 59. hit 152 48. hit 152 37. hit 152 26.
  addr 151 46. apply route_last.
Qed.

Lemma rs1_base : routes (VExprId w_rs1) (VExprId w__GEN_4495) (VExprId w__GEN_4496).
Proof.
  gate 207 16.
  hit 207 17. hit 205 38. hit 203 57. hit 202 15. hit 200 32.
  hit 198 59. hit 197 19. hit 195 45. hit 193 61. hit 192 23.
  hit 190 49.
  exact rs1_low.
Qed.

Lemma rs2_base : routes (VExprId w_rs2) (VExprId w__GEN_4497) (VExprId w__GEN_4498).
Proof.
  gate 207 18.
  hit 207 19. hit 205 39. hit 203 58. hit 202 16. hit 200 33.
  hit 198 60. hit 197 20. hit 195 46. hit 193 62. hit 192 24.
  hit 190 50. hit 189 12. hit 187 37. hit 185 63. hit 184 25.
  hit 182 51. hit 181 12. hit 179 38. hit 164 17. hit 164 13.
  hit 164 9. hit 153 18. hit 153 7. hit 152 60. hit 152 49.
  hit 152 38.
  addr 152 27. apply route_last.
Qed.

(* The generated priority tree adds operand reads for system instructions. *)
Lemma rs1_system : routes (VExprId w_rs1) (VExprId w__GEN_4612) (VExprId w__GEN_4613).
Proof.
  gate 217 61. addr 217 62. apply route_mux; [|exact rs1_base].
  gate 217 52. addr 217 53. apply route_mux; [exact rs1_base|].
  intros _ v E. exact E.
Qed.

Lemma rs2_system : routes (VExprId w_rs2) (VExprId w__GEN_4614) (VExprId w__GEN_4615).
Proof.
  gate 217 63. addr 218 0. apply route_mux; [|exact rs2_base].
  gate 217 54. addr 217 55. apply route_mux; [exact rs2_base|].
  intros _ v E. exact E.
Qed.

Lemma rs1_csr_write : routes (VExprId w_rs1) (VExprId w__GEN_6247) (VExprId w__GEN_6248).
Proof.
  gate 240 55. addr 240 56. apply route_mux; [|exact rs1_system].
  gate 240 19. hit 240 20. exact rs1_system.
Qed.

Lemma rs1_csr_set : routes (VExprId w_rs1) (VExprId w__GEN_8322) (VExprId w__GEN_8323).
Proof.
  gate 243 2. addr 243 3. apply route_mux; [|exact rs1_csr_write].
  gate 242 30. addr 242 31. apply route_mux; [|exact rs1_csr_write].
  gate 241 58. hit 241 59. exact rs1_csr_write.
Qed.

Lemma rs1_csr_clear : routes (VExprId w_rs1) (VExprId w__GEN_10397) (VExprId w__GEN_10398).
Proof.
  gate 245 13. addr 245 14. apply route_mux; [|exact rs1_csr_set].
  gate 244 41. addr 244 42. apply route_mux; [|exact rs1_csr_set].
  gate 244 5. hit 244 6. exact rs1_csr_set.
Qed.

Theorem read_rs1 : active (rd w_io_commit_readRs1) = true ->
  forall v, rd w_io_commit_rs1Addr = Sret v -> rd w_rs1 = Sret v.
Proof.
  change (routes (VExprId w_rs1) (VExprId w_io_commit_readRs1) (VExprId w_io_commit_rs1Addr)).
  gate 255 51. addr 255 52. apply route_mux; [discriminate|].
  gate 253 57. addr 253 58. apply route_and.
  gate 252 40. addr 252 41. apply route_and. exact rs1_csr_clear.
Qed.

Theorem read_rs2 : active (rd w_io_commit_readRs2) = true ->
  forall v, rd w_io_commit_rs2Addr = Sret v -> rd w_rs2 = Sret v.
Proof.
  change (routes (VExprId w_rs2) (VExprId w_io_commit_readRs2) (VExprId w_io_commit_rs2Addr)).
  gate 255 53. addr 255 54. apply route_mux; [discriminate|].
  gate 253 59. addr 253 60. apply route_and.
  gate 252 42. addr 252 43. apply route_and. exact rs2_system.
Qed.

(* The rs signals themselves are another pair of priority trees. Some
   instructions expose a field without requesting a register read. *)
Lemma route_extra src c g f : routes src g f ->
  routes src g (VExprCond c src f).
Proof.
  intros R H v E. destruct (active (ev c)) eqn:C.
  - exact (mux_hit _ _ _ _ C E).
  - exact (R H v (mux_miss _ _ _ _ C E)).
Qed.

Definition decimal (z : Z) : @VExpr nat :=
  VExprPriLiteral (VPriLiteralNumber (VNumberIntegral (VIntegralDecimal (VDecimalNumberNB z)))).
Definition inst_field (hi lo : Z) :=
  VExprPriSelectConstRange (VExprId w_inst) (decimal hi) (decimal lo).
Definition field1 := inst_field 19 15.
Definition field2 := inst_field 24 20.
Ltac extra b i := addr b i; apply route_extra.
Ltac system_field b i b' i' :=
  gate b i; addr b' i'; apply route_mux; [intros _ v E; exact E|].

Lemma field1_low : routes field1 (VExprId w__GEN_3253) (VExprId w__GEN_3249).
Proof.
  gate 189 10.
  hit 129 52. hit 129 51. hit 129 50. hit 129 49. hit 129 48.
  hit 129 47. hit 129 46. hit 129 45. hit 129 44. hit 129 43.
  hit 129 42. hit 129 41. hit 129 40. hit 129 39. hit 129 38.
  hit 129 37. hit 129 36. hit 129 35. hit 129 34. hit 129 33.
  hit 129 32. hit 129 31. hit 129 30. hit 129 29. hit 129 28.
  hit 129 27. hit 129 26. hit 129 25. hit 129 24. hit 129 23.
  addr 129 22. apply route_last.
Qed.

Lemma field1_base : routes field1 (VExprId w__GEN_4495) (VExprId w__GEN_4491).
Proof.
  gate 207 16.
  hit 130 2. hit 130 1. hit 130 0. hit 129 63. hit 129 62.
  hit 129 61. hit 129 60. hit 129 59.
  extra 129 58. extra 129 57. extra 129 56.
  hit 129 55. hit 129 54. hit 129 53. exact field1_low.
Qed.

Lemma field2_base : routes field2 (VExprId w__GEN_4497) (VExprId w__GEN_4490).
Proof.
  gate 207 18.
  hit 135 22. hit 135 21. hit 135 20. hit 135 19. hit 135 18.
  hit 135 17. hit 135 16. hit 135 15. hit 135 14. hit 135 13.
  hit 135 12. hit 135 11. hit 135 10. hit 135 9. hit 135 8.
  hit 135 7. hit 135 6. hit 135 5. hit 135 4. hit 135 3.
  hit 135 2. hit 135 1. hit 135 0. hit 134 63. hit 134 62.
  hit 134 61. addr 134 60. apply route_last.
Qed.

Lemma rs1_field : routes field1 (VExprId w_io_commit_readRs1) (VExprId w_rs1).
Proof.
  gate 255 51. addr 130 17. apply route_mux; [discriminate|].
  gate 253 57. addr 130 16. apply route_and.
  gate 252 40. addr 130 15. apply route_and.
  extra 130 14. extra 130 13. extra 130 12. extra 130 11.
  system_field 245 13 130 10. system_field 243 2 130 9.
  system_field 240 55 130 8. system_field 217 61 130 7.
  extra 130 6. extra 130 5. extra 130 4. extra 130 3.
  exact field1_base.
Qed.
Lemma rs2_field : routes field2 (VExprId w_io_commit_readRs2) (VExprId w_rs2).
Proof.
  gate 255 53. addr 135 26. apply route_mux; [discriminate|].
  gate 253 59. addr 135 25. apply route_and.
  gate 252 42. addr 135 24. apply route_and.
  system_field 217 63 135 23. exact field2_base.
Qed.

Theorem decode_rs1 : active (rd w_io_commit_readRs1) = true ->
  forall v, rd w_io_commit_rs1Addr = Sret v -> ev field1 = Sret v.
Proof. intros H v E. exact (rs1_field H v (read_rs1 H v E)). Qed.

Theorem decode_rs2 : active (rd w_io_commit_readRs2) = true ->
  forall v, rd w_io_commit_rs2Addr = Sret v -> ev field2 = Sret v.
Proof. intros H v E. exact (rs2_field H v (read_rs2 H v E)). Qed.

Lemma rs1_encoding : routes (VExprId w_encoding) (VExprId w_io_commit_readRs1) (VExprId w_inst).
Proof.
  gate 255 51. addr 128 9. apply route_mux; [discriminate|].
  gate 253 57. addr 128 8. apply route_and.
  gate 252 40. addr 128 7. apply route_and. intros _ v E. exact E.
Qed.
Lemma rs2_encoding : routes (VExprId w_encoding) (VExprId w_io_commit_readRs2) (VExprId w_inst).
Proof.
  gate 255 53. addr 128 9. apply route_mux; [discriminate|].
  gate 253 59. addr 128 8. apply route_and.
  gate 252 42. addr 128 7. apply route_and. intros _ v E. exact E.
Qed.

Local Open Scope Z_scope.
Lemma field_ok hi lo v g z :
  routes (VExprId w_encoding) (VExprId g) (VExprId w_inst) ->
  active (rd g) = true ->
  rd w_encoding = bv 32 z ->
  ev (inst_field hi lo) = Sret v ->
  rd w_inst = bv 32 z.
Proof.
  intros R H B.
  unfold ev, inst_field, decimal. cbn [evalExpr]. fold rd.
  destruct (rd w_inst) as [i|] eqn:E; [|discriminate].
  pose proof (R H i E) as I. change (rd w_encoding = Sret i) in I.
  rewrite B in I. now symmetry.
Qed.

Theorem decode_rs1_word z v :
  active (rd w_io_commit_readRs1) = true -> rd w_encoding = bv 32 z ->
  0 <= z < 2^32 -> rd w_io_commit_rs1Addr = Sret v ->
  rd w_io_commit_rs1Addr = bv 5 (Z.land (Z.shiftr z 15) 31).
Proof.
  intros H B Zr E. pose proof (decode_rs1 H v E) as M.
  pose proof (field_ok _ _ _ _ _ rs1_encoding H B M) as F.
  rewrite E, <- M. unfold ev, field1, inst_field, decimal. cbn [evalExpr]. fold rd. rewrite F.
  change (bv 5 (Z.land (Z.shiftr (z mod 2^32) 15) 31) = bv 5 (Z.land (Z.shiftr z 15) 31)).
  now rewrite Z.mod_small.
Qed.
Theorem decode_rs2_word z v :
  active (rd w_io_commit_readRs2) = true -> rd w_encoding = bv 32 z ->
  0 <= z < 2^32 -> rd w_io_commit_rs2Addr = Sret v ->
  rd w_io_commit_rs2Addr = bv 5 (Z.land (Z.shiftr z 20) 31).
Proof.
  intros H B Zr E. pose proof (decode_rs2 H v E) as M.
  pose proof (field_ok _ _ _ _ _ rs2_encoding H B M) as F.
  rewrite E, <- M. unfold ev, field2, inst_field, decimal. cbn [evalExpr]. fold rd. rewrite F.
  change (bv 5 (Z.land (Z.shiftr (z mod 2^32) 20) 31) = bv 5 (Z.land (Z.shiftr z 20) 31)).
  now rewrite Z.mod_small.
Qed.
End Decode.
