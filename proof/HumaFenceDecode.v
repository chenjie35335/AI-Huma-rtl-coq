(* Extract the source of each nonzero fence action from the actual generated
   Sv32 RiscvTrans. No instruction classification premise is needed. *)
From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
Require Import RiscvTrans_Circuit.
From Huma Require Import HumaCsrChecker HumaDecodeRead.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Existing Instance HumaCsrChecker.vids.
#[local] Existing Instance HumaCsrChecker.vops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.

Section Ref.
Context (decls : Decls) (fs : Funcs) (pos : hpath) (iw : IFW) (updates : NW).
Let rd := wfind decls pos iw updates.
Let ev := evalExpr decls fs pos iw updates.
Hypothesis settled : decode_settled decls fs pos iw updates.

Lemma both_active c g :
    active (ev (VExprBinOp VBinBAnd c g)) = true ->
    active (ev c) = true /\ active (ev g) = true.
Proof.
  unfold ev. cbn [evalExpr].
  destruct (evalExpr decls fs pos iw updates c) as [x|]; [|discriminate].
  destruct (evalExpr decls fs pos iw updates g) as [y|]; [|discriminate].
  cbn [active sfbits hbits].
  destruct (sz_is_zero (hbits x)) eqn:X.
  - rewrite (and_zero _ _ (or_introl X)). discriminate.
  - destruct (sz_is_zero (hbits y)) eqn:Y; [|easy].
    rewrite (and_zero _ _ (or_intror Y)). discriminate.
Qed.

Definition issued := active (rd w_takeInterrupt) = false /\
                     active (rd w_io_valid) = true /\ active (rd w_fetched) = true.

Ltac rhs b i H :=
  let block := eval cbv [nth blocks app] in (nth b blocks items_0) in
  let item := eval cbv [item_at block] in (item_at i block) in
  lazymatch item with
  | Some (VModuleItemNonPort (VNonPortModuleOrGenerateItem (VModuleOrGenerateItemCommon
    (VModuleCommonItemContAssign (VContAssignNet (VAssignsOne (VAssignO (sv_expr_id ?x) ?e))))))) =>
      let EQ := fresh "wire" in pose proof (settled b i x e eq_refl) as EQ;
      change (rd x = ev e) in EQ;
      change (active (rd x) = true) in H; rewrite EQ in H; clear EQ
  end.

Local Open Scope nat_scope.
Ltac select H key cond :=
  apply mux_active in H;
  cbn [evalExpr sv_expr_id] in H; fold rd in H;
  destruct (active (rd key)) eqn:cond; [try discriminate|try discriminate].

Lemma order_active : active (rd w_io_fence_order) = true ->
    issued /\ active (rd w__T_584) = true.
Proof.
  intro H. rhs 254 34 H. select H w_takeInterrupt A.
  rhs 253 62 H. select H w_io_valid B.
  rhs 252 45 H. select H w_fetched C.
  rhs 194 42 H. select H w__T_584 D.
  repeat split; assumption.
Qed.
Lemma instruction_active : active (rd w_io_fence_instruction) = true ->
    issued /\ active (rd w__T_2606) = true.
Proof.
  intro H. rhs 254 35 H. select H w_takeInterrupt A.
  rhs 254 5 H. apply both_active in H as [B H].
  rhs 252 52 H. apply both_active in H as [C H].
  repeat split; assumption.
Qed.
Lemma translation_active : active (rd w_io_fence_translation) = true ->
    issued /\ active (rd w__T_768) = true /\ active (rd w__T_781) = false.
Proof.
  intro H. rhs 254 36 H. select H w_takeInterrupt A.
  rhs 254 4 H. apply both_active in H as [B H].
  rhs 252 51 H. apply both_active in H as [C H].
  rhs 218 5 H. apply both_active in H as [D H].
  rhs 217 60 H. select H w__T_781 E.
  repeat split; assumption.
Qed.

Local Open Scope Z_scope.
Context (instruction : Z).
Hypothesis Instr : rd w_inst = bv 32 instruction.

Lemma field_mask value mask :
  0 <= mask < 2^32 ->
  ((Z.land ((value mod 2^32) mod 2^32) ((mask mod 2^32) mod 2^32)) mod 2^32)
   = Z.land value mask.
Proof.
  intro M. rewrite !Z.mod_mod by discriminate. rewrite (Z.mod_small mask _ M).
  rewrite <- !Z.land_ones by lia.
  rewrite <- !Z.land_assoc.
  rewrite (Z.land_ones mask 32) by lia. rewrite (Z.mod_small mask _ M).
  rewrite (Z.land_comm (Z.ones 32) mask), (Z.land_ones mask 32) by lia.
  now rewrite (Z.mod_small mask _ M).
Qed.

Lemma test_field value mask code :
  0 <= mask < 2^32 -> 0 <= code < 2^32 ->
  active (Sret (HMapBits
    (binOpFunc VBinEq (Build_SZ code 32 false)
      (binOpFunc VBinBAnd (Build_SZ value 32 false) (Build_SZ mask 32 false))))) = true ->
  Z.land value mask = code.
Proof.
  intros M C.
  change (negb (Z.eqb
    ((Z.b2z (Z.eqb (code mod 2^32)
       (Z.land ((value mod 2^32) mod 2^32) ((mask mod 2^32) mod 2^32) mod 2^32))) mod 2) 0) = true ->
    Z.land value mask = code).
  rewrite field_mask by exact M. rewrite (Z.mod_small code _ C).
  destruct (Z.eqb_spec code (Z.land value mask)); [easy|discriminate].
Qed.

Local Open Scope nat_scope.
Ltac mask_wire i H :=
  let item := eval cbv [item_at items_128] in (item_at i items_128) in
  lazymatch item with
  | Some (VModuleItemNonPort (VNonPortModuleOrGenerateItem (VModuleOrGenerateItemCommon
    (VModuleCommonItemContAssign (VContAssignNet (VAssignsOne (VAssignO (sv_expr_id ?x) ?e))))))) =>
      let EQ := fresh "mask" in pose proof (settled 128 i x e eq_refl) as EQ;
      change (rd x = ev e) in EQ;
      unfold ev in H, EQ; cbn [evalExpr sv_expr_id] in H, EQ;
      fold rd in H, EQ; rewrite EQ, Instr in H
  end.

Theorem order_opcode : active (rd w_io_fence_order) = true ->
    issued /\ Z.land instruction 0x707f = 0x000f%Z.
Proof.
  intro A. destruct (order_active A) as [L H]. split; [exact L|].
  rhs 128 59 H. mask_wire 10 H.
  apply test_field; [lia|lia|exact H].
Qed.

Theorem instruction_opcode : active (rd w_io_fence_instruction) = true ->
    issued /\ Z.land instruction 0x707f = 0x100f%Z.
Proof.
  intro A. destruct (instruction_active A) as [L H]. split; [exact L|].
  rhs 128 35 H. mask_wire 10 H.
  apply test_field; [lia|lia|exact H].
Qed.

Theorem translation_opcode : active (rd w_io_fence_translation) = true ->
    issued /\ Z.land instruction 0xfe007fff = 0x12000073%Z /\
    active (rd w__T_781) = false.
Proof.
  intro A. destruct (translation_active A) as [L [H P]].
  split; [exact L|]. split; [|exact P].
  rhs 128 43 H. mask_wire 42 H.
  apply test_field; [lia|lia|exact H].
Qed.
End Ref.

(* The reference side of the joint contract uses the three decoded masks
   above. On the processor side, only the per-class ROB obligations remain.
   The one-step IDU/ROB parts are independently checked by huma_fence_sat.py.
   The instruction-at-dispatch to ROB correspondence still needs the history. *)
From Huma Require Import HumaGuard HumaRead HumaFence.
Local Opaque observer_decls wfind.
Local Open Scope Z_scope.
Section Joined.
Context (decls : Decls) (fs : Funcs) (pos : hpath) (iw : IFW) (updates : NW).
Let rd := wfind decls pos iw updates.
Context (s : Sample) (instruction : Z)
        (valid running : bool) (kind : Z) (pending exception fi sf : bool)
        (pairs : Z) (ireq treq : bool).
Let is_fence := kind =? 8.
Let live := issued decls pos iw updates.
Hypotheses
  (Settle : decode_settled decls fs pos iw updates)
  (Instr : rd w_inst = bv 32 instruction)
  (Order : rd RiscvTrans_Circuit.w_io_fence_order = bits 16 pairs)
  (IReq : rd RiscvTrans_Circuit.w_io_fence_instruction = flag ireq)
  (TReq : rd RiscvTrans_Circuit.w_io_fence_translation = flag treq)
  (Size : 0 <= pairs < 2^16)
  (V : pin s w_io_instCommit_valid = flag valid)
  (R : pin s w__checkInst_T_4 = flag running)
  (O : pin s w_io_fence_order = bits 16 (full_order (is_fence && negb pending && negb exception)))
  (I : pin s w_io_fence_instruction = flag fi)
  (T : pin s w_io_fence_translation = flag sf)
  (VA : pin s w_io_fence_allVA = flag sf)
  (AS : pin s w_io_fence_allASID = flag sf)
  (RO : pin s w_specCore_io_fence_order = rd RiscvTrans_Circuit.w_io_fence_order)
  (RI : pin s w_specCore_io_fence_instruction = rd RiscvTrans_Circuit.w_io_fence_instruction)
  (RT : pin s w_specCore_io_fence_translation = rd RiscvTrans_Circuit.w_io_fence_translation)
  (Mask : fence_settled s CheckerWithAction_Circuit.items_8 37)
  (Gen : fence_settled s CheckerWithAction_Circuit.items_10 55).

(* RV32 type encoding from rob_pkg.  The class conditions do not refer to
   any checker's action outputs or comparisons. *)
Hypotheses
  (F : valid = true -> running = true -> live ->
       Z.land instruction 0x707f = 0x000f -> kind = 8 /\ exception = false)
  (FI : valid = true -> running = true -> live ->
       Z.land instruction 0x707f = 0x100f -> kind = 13 /\ exception = false)
  (SF : valid = true -> running = true -> live ->
       Z.land instruction 0xfe007fff = 0x12000073 -> active (rd w__T_781) = false ->
       kind = 12 /\ exception = false)
  (Drain : valid = true -> kind = 8 -> exception = false -> pending = false)
  (BT : valid = true -> exception = false -> sf = (kind =? 12))
  (BI : valid = true -> exception = false -> fi = (kind =? 13)).

Theorem joined_fence_contract : fence_contract s.
Proof.
  exists valid,running,is_fence,pending,exception,fi,sf,pairs,ireq,treq.
  rewrite RO,RI,RT,Order,IReq,TReq.
  do 10 (split; [first [assumption|reflexivity]|]).
  split; [exact Size|]. split; [exact Mask|]. split; [exact Gen|].
  split.
  - intros H E NZ.
    assert (A : active (rd RiscvTrans_Circuit.w_io_fence_order) = true).
    { rewrite Order. change (negb (pairs mod 2^16 =? 0) = true).
      rewrite Z.mod_small by exact Size. now rewrite negb_true_iff, Z.eqb_neq. }
    destruct (order_opcode _ _ _ _ _ Settle _ Instr A) as [L M].
    destruct (F H E L M) as [K X]. unfold is_fence. rewrite K. split; [reflexivity|exact X].
  - split.
    + intros H K X. exact (Drain H (proj1 (Z.eqb_eq _ _) K) X).
    + split.
      * intros H E Q.
        assert (A : active (rd RiscvTrans_Circuit.w_io_fence_instruction) = true)
          by (rewrite IReq,Q; reflexivity).
        destruct (instruction_opcode _ _ _ _ _ Settle _ Instr A) as [L M].
        destruct (FI H E L M) as [K X]. rewrite (BI H X), K. reflexivity.
      * intros H E Q.
        assert (A : active (rd RiscvTrans_Circuit.w_io_fence_translation) = true)
          by (rewrite TReq,Q; reflexivity).
        destruct (translation_opcode _ _ _ _ _ Settle _ Instr A) as [L [M P]].
        destruct (SF H E L M P) as [K X]. rewrite (BT H X), K. reflexivity.
Qed.
End Joined.
