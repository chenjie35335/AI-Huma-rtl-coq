(* Generated RiscvTrans store cone. Unfold the actual VerilRocq commands
   from a settled child sample. The pre-state rs2 and page walk are separate
   from the store decoder, lane mask, valid and output muxes proved here. *)
From Coq Require Import List ZArith Lia Bool.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaCsrChecker HumaStoreChecker HumaStore LatestVisibleWrite.
Require CheckerWithAction_Verification.
From Huma Require HumaRefLinks HumaSettled HumaRefSettled.
Require Import RiscvTrans_Circuit.
Local Open Scope Z_scope.
#[local] Existing Instance HumaCsrChecker.vids.
#[local] Existing Instance HumaCsrChecker.vops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Opaque wfind RiscvTrans_Verification.generated_decls.

Module ReferenceStore.
Module C := CheckerWithAction_Verification.
Section Store.
Context (s : C.Sample).
Context (children : C.Children) (inputs regs : State).
Hypothesis Sampled : C.generated_sample children inputs regs s.
Let decls := RiscvTrans_Verification.generated_decls.
Let fs : Funcs := fmapEmpty.
Let pos : hpath := nil.
Let iw := fst (RiscvTrans_Verification.sample_state (C.sample_child_1077 s)).
Let updates := HMapEmpty.
Let rd := wfind decls pos iw updates.
Let ev := evalExpr decls fs pos iw updates.
Definition stable xs := forall n x e,
  item_at n xs = Some (net x e) -> rd x = ev e.
Let H128 : stable items_128 := HumaRefSettled.checker_sample_decode _ _ _ _ Sampled 128%nat.
Let H133 : stable items_133 := HumaRefSettled.checker_sample_decode _ _ _ _ Sampled 133%nat.
Let H153 : stable items_153 := HumaRefSettled.checker_sample_decode _ _ _ _ Sampled 153%nat.
Let H164 : stable items_164 := HumaRefSettled.checker_sample_decode _ _ _ _ Sampled 164%nat.
Let H252 : stable items_252 := HumaRefSettled.checker_sample_decode _ _ _ _ Sampled 252%nat.
Let H253 : stable items_253 := HumaRefSettled.checker_sample_decode _ _ _ _ Sampled 253%nat.
Let H254 : stable items_254 := HumaRefSettled.checker_sample_decode _ _ _ _ Sampled 254%nat.

Ltac at_wire xs H n :=
  let m := eval cbn [item_at xs] in (item_at n xs) in
  lazymatch m with
  | Some (VModuleItemNonPort (VNonPortModuleOrGenerateItem (VModuleOrGenerateItemCommon
    (VModuleCommonItemContAssign (VContAssignNet (VAssignsOne (VAssignO (sv_expr_id ?x) ?e))))))) =>
      rewrite (H n x e eq_refl); unfold ev; cbn [evalExpr sv_expr_id econs sfbits evalPriLiteral]; fold rd
  end.

Lemma extend x : 0 <= x < 2^32 -> rd w__GEN_616 = bv 32 x ->
  rd w__GEN_17788 = bv 64 x.
Proof.
  intros R X. at_wire items_164 H164 6%nat. rewrite X.
  change (Sret (HMapBits (cast64 (szBOr (Build_SZ 0 64 false)
     (szBShl (cast64 (Build_SZ x 32 false)) (Build_SZ 0 32 false))))) = bv 64 x).
  assert (R64 : 0 <= x < 2^64) by lia.
  assert (P: cast64 (Build_SZ x 32 false) = Build_SZ x 64 false)
    by (apply mask64_unsigned_value; lia).
  rewrite P.
  assert (Q: szBOr (Build_SZ 0 64 false)
    (szBShl (Build_SZ x 64 false) (Build_SZ 0 32 false)) = Build_SZ x 64 false).
  { change (Build_SZ (Z.lor 0 (((Z.shiftl (x mod 2^64) 0) mod 2^64) mod 2^64)) 64 false =
        Build_SZ x 64 false).
    rewrite Z.lor_0_l, Z.shiftl_0_r. rewrite !Z.mod_mod by discriminate.
    rewrite (Z.mod_small _ _ R64). reflexivity. }
  rewrite Q. unfold cast64. rewrite mask64_unsigned_value by lia. reflexivity.
Qed.

Lemma masked_inputs x : 0 <= x < 2^32 -> rd w__GEN_616 = bv 32 x ->
  rd w__mem_write_data_T_8 = bv 64 (Z.land x 255) /\
  rd w__mem_write_data_T_17 = bv 64 (Z.land x 65535) /\
  rd w__mem_write_data_T_26 = bv 64 (Z.land x 4294967295).
Proof.
  intros R X. pose proof (extend _ R X) as E.
  assert (R64: 0 <= x < 2^64) by lia.
  split; [at_wire items_164 H164 7%nat |split;
    [at_wire items_164 H164 11%nat |at_wire items_164 H164 15%nat]].
  all: rewrite E.
  all: match goal with |- _ = bv 64 (Z.land ?v ?m) =>
     change (bv 64 (Z.land ((v mod 2^64) mod 2^64) m) = bv 64 (Z.land v m))
    end; rewrite Zmod_mod, (Z.mod_small _ _ R64); reflexivity.
Qed.

Definition op f := 35 + 4096*f.
Lemma store_opcode instruction f :
  0 <= instruction < 2^32 -> Z.land instruction 0x707f = op f ->
  rd w_inst = bv 32 instruction -> rd w__T_391 = bv 32 (op f).
Proof.
  intros R Code Inst. at_wire items_128 H128 10%nat. rewrite Inst.
  change (bv 32 (Z.land ((instruction mod 2^32) mod 2^32) 0x707f) = bv 32 (op f)).
  rewrite Zmod_mod, (Z.mod_small _ _ R), Code. reflexivity.
Qed.

Definition sizes f := f=0 \/ f=1 \/ f=2.
Lemma store_hits f : sizes f -> rd w__T_391 = bv 32 (op f) ->
  rd w__T_374 = bv 1 (Z.b2z (f =? 0)) /\
  rd w__T_383 = bv 1 (Z.b2z (f =? 1)) /\
  rd w__T_392 = bv 1 (Z.b2z (f =? 2)).
Proof.
  intros S Code. split; [at_wire items_128 H128 13%nat|split;
     [at_wire items_128 H128 12%nat | at_wire items_128 H128 11%nat]].
  all: rewrite Code; destruct S as [-> | [-> | ->]]; reflexivity.
Qed.

Hypothesis Valid : rd w_io_valid = bv 1 1.
Hypothesis Fetched : rd w_fetched = bv 1 1.
Hypothesis Normal : rd w_takeInterrupt = bv 1 0.

Lemma selected_data f x : sizes f -> rd w__T_391 = bv 32 (op f) ->
  0 <= x < 2^32 -> rd w__GEN_616 = bv 32 x ->
  rd w__GEN_17503 = bv 64 (Z.land x (spec_mask (8*2^f))).
Proof.
  intros S Code R X. destruct (masked_inputs _ R X) as [B [H W]].
  destruct (store_hits _ S Code) as [SB [SH SW]].
  at_wire items_254 H254 17%nat.
  at_wire items_253 H253 61%nat.
  at_wire items_252 H252 44%nat.
  at_wire items_164 H164 18%nat.
  at_wire items_164 H164 14%nat.
  at_wire items_164 H164 10%nat.
  rewrite Normal, Valid, Fetched, SW, SH, SB, W, H, B.
  destruct S as [-> | [-> | ->]]; reflexivity.
Qed.

Lemma data_output f x : sizes f -> rd w__T_391 = bv 32 (op f) ->
  0 <= x < 2^32 -> rd w__GEN_616 = bv 32 x ->
  rd w_io_mem_write_data = bv 32 (Z.land x (spec_mask (8*2^f))).
Proof.
  intros S Code R X. at_wire items_254 H254 33%nat.
  rewrite (selected_data _ _ S Code R X).
  set (payload := Z.land x (spec_mask (8*2^f))).
  assert (R32: 0 <= payload < 2^32).
  { apply (bitwise_bounded Z.land andb _ _ 32 Z.land_spec eq_refl ltac:(lia) R).
    apply mask_bound32. destruct S as [-> | [-> | ->]]; [left|right;left|right;right]; reflexivity. }
  assert (R64: 0 <= payload < 2^64) by lia.
  change (bv 32 (Z.land (Z.shiftr (payload mod 2^64) 0) (Z.ones 32)) = bv 32 payload).
  rewrite Z.shiftr_0_r, Z.land_ones, (Z.mod_small _ _ R64), (Z.mod_small _ _ R32) by lia.
  reflexivity.
Qed.

Ltac decode_at n := at_wire items_128 H128 n.
Ltac decode_tests :=
  decode_at 14%nat; decode_at 15%nat; decode_at 16%nat;
  decode_at 17%nat; decode_at 18%nat.
Lemma store_controls f : sizes f -> rd w__T_391 = bv 32 (op f) ->
  rd w_dataValid = bv 1 1 /\ rd w_dataStore = bv 1 1 /\
  rd w_dataWidth = bv 7 (8*2^f).
Proof.
  intros S Code. destruct (store_hits _ S Code) as [SB [SH SW]].
  split; [|split].
  - decode_at 23%nat. decode_at 22%nat. decode_at 21%nat. decode_at 20%nat.
    decode_at 19%nat. decode_tests.
    rewrite Code, SW, SH, SB, Normal, Valid, Fetched.
    destruct S as [-> | [-> | ->]]; reflexivity.
  - at_wire items_133 H133 62%nat. at_wire items_133 H133 61%nat.
    at_wire items_133 H133 60%nat. at_wire items_133 H133 59%nat.
    rewrite SW, SH, SB, Normal, Valid, Fetched.
    destruct S as [-> | [-> | ->]]; reflexivity.
  - decode_at 34%nat. decode_at 33%nat. decode_at 32%nat. decode_at 31%nat.
    decode_at 30%nat. decode_at 29%nat. decode_at 28%nat. decode_at 27%nat.
    decode_at 26%nat. decode_at 25%nat. decode_at 24%nat. decode_tests.
    rewrite Code, SW, SH, SB, Normal, Valid, Fetched.
    destruct S as [-> | [-> | ->]]; reflexivity.
Qed.

Lemma store_width f : sizes f -> rd w__T_391 = bv 32 (op f) ->
  rd w_io_mem_write_memWidth = bv 6 (8*2^f).
Proof.
  intros S Code. destruct (store_controls _ S Code) as [DV [DS DW]].
  at_wire items_254 H254 32%nat. at_wire items_254 H254 18%nat.
  at_wire items_254 H254 11%nat. at_wire items_253 H253 4%nat.
  at_wire items_252 H252 60%nat.
  rewrite DV, DS, DW, Normal, Valid.
  destruct S as [-> | [-> | ->]]; reflexivity.
Qed.

Lemma store_enable f fault : sizes f -> rd w__T_391 = bv 32 (op f) ->
  rd w_dataFault = bv 1 (Z.b2z fault) ->
  rd w_io_mem_write_valid = bv 1 (Z.b2z (negb fault)).
Proof.
  intros S Code Fault. destruct (store_controls _ S Code) as [DV [DS DW]].
  at_wire items_254 H254 30%nat. at_wire items_254 H254 10%nat.
  at_wire items_253 H253 3%nat. at_wire items_252 H252 59%nat.
  at_wire items_153 H153 29%nat.
  rewrite DV, DS, Normal, Valid, Fault.
  destruct fault; reflexivity.
Qed.

Theorem store_outputs inst f x fault :
  0 <= inst < 2^32 -> Z.land inst 0x707f = op f -> sizes f ->
  rd w_inst = bv 32 inst ->
  0 <= x < 2^32 -> rd w__GEN_616 = bv 32 x ->
  rd w_dataFault = bv 1 (Z.b2z fault) ->
  rd w_io_mem_write_valid = bv 1 (Z.b2z (negb fault)) /\
  rd w_io_mem_write_memWidth = bv 6 (8*2^f) /\
  rd w_io_mem_write_data = bv 32 (Z.land x (spec_mask (8*2^f))).
Proof.
  intros Range Op S Inst R X Fault.
  pose proof (store_opcode _ _ Range Op Inst) as C.
  split; [exact (store_enable _ _ S C Fault)|].
  split; [exact (store_width _ S C)|exact (data_output _ _ S C R X)].
Qed.

Let H134 : stable items_134 := HumaRefSettled.checker_sample_decode _ _ _ _ Sampled 134%nat.
Let H231 : stable items_231 := HumaRefSettled.checker_sample_decode _ _ _ _ Sampled 231%nat.

Lemma store_fault f (aligned translated : bool) :
  sizes f -> rd w__T_391 = bv 32 (op f) ->
  rd w_aligned_1 = bv 1 (Z.b2z aligned) ->
  rd w_translated_1 = bv 1 (Z.b2z translated) ->
  rd w_dataFault = bv 1 (Z.b2z (negb (aligned && translated))).
Proof.
  intros S Code A T. destruct (store_controls _ S Code) as [DV _].
  at_wire items_153 H153 28%nat. at_wire items_153 H153 27%nat.
  at_wire items_153 H153 26%nat. at_wire items_133 H133 37%nat.
  at_wire items_134 H134 17%nat.
  rewrite DV, Normal, Valid, A, T. destruct aligned, translated; reflexivity.
Qed.

Lemma store_address f fault va pa :
  sizes f -> rd w__T_391 = bv 32 (op f) ->
  rd w_dataFault = bv 1 (Z.b2z fault) ->
  rd w_dataVA = bv 32 va -> rd w_pa = bv 32 pa ->
  rd w_io_mem_write_addr = bv 32 (if fault then va else pa).
Proof.
  intros S Code Fault VA PA. destruct (store_controls _ S Code) as [DV [DS _]].
  at_wire items_254 H254 31%nat. at_wire items_231 H231 17%nat.
  at_wire items_231 H231 16%nat. at_wire items_231 H231 15%nat.
  at_wire items_231 H231 10%nat.
  rewrite DV, DS, Valid, Normal, Fault, VA, PA. destruct fault; reflexivity.
Qed.

Theorem translated_store inst f x va pa (aligned translated : bool) :
  0 <= inst < 2^32 -> Z.land inst 0x707f = op f -> sizes f ->
  rd w_inst = bv 32 inst ->
  0 <= x < 2^32 -> rd w__GEN_616 = bv 32 x ->
  rd w_aligned_1 = bv 1 (Z.b2z aligned) ->
  rd w_translated_1 = bv 1 (Z.b2z translated) ->
  rd w_dataVA = bv 32 va -> rd w_pa = bv 32 pa ->
  rd w_io_mem_write_valid = bv 1 (Z.b2z (aligned && translated)) /\
  rd w_io_mem_write_addr = bv 32 (if aligned && translated then pa else va) /\
  rd w_io_mem_write_memWidth = bv 6 (8*2^f) /\
  rd w_io_mem_write_data = bv 32 (Z.land x (spec_mask (8*2^f))).
Proof.
  intros R Op S Inst RX X A T VA PA.
  pose proof (store_opcode _ _ R Op Inst) as C.
  pose proof (store_fault _ _ _ S C A T) as F.
  destruct (store_outputs _ _ _ _ R Op S Inst RX X F) as [V WD].
  pose proof (store_address _ _ _ _ S C F VA PA) as Addr.
  rewrite Bool.negb_involutive in V. split; [exact V|]. split; [|exact WD].
  destruct (aligned && translated); exact Addr.
Qed.

(* Even an inactive expression is evaluated by VerilRocq. Totality on the
   unselected arm suffices, regardless of the pending store's value. *)
Lemma interrupt_kills_store pending :
  rd w_takeInterrupt = bv 1 1 -> rd w__GEN_17407 = Sret pending ->
  rd w_io_mem_write_valid = bv 1 0.
Proof.
  intros Irq Prev. at_wire items_254 H254 30%nat. rewrite Irq, Prev. reflexivity.
Qed.

(* Compose the child output cone with the parent checker and the DUT
   history. The cross-module premises concern wiring only, not expected
   values of those outputs. Keep the asynchronous case independent. *)
Let pin_valid : read s C.w_specCore_io_mem_write_valid = rd w_io_mem_write_valid := HumaRefLinks.sample_output _ _ _ _ Sampled w_io_mem_write_valid C.w_specCore_io_mem_write_valid ltac:(vm_compute;reflexivity).
Let pin_addr : read s C.w_specCore_io_mem_write_addr = rd w_io_mem_write_addr := HumaRefLinks.sample_output _ _ _ _ Sampled w_io_mem_write_addr C.w_specCore_io_mem_write_addr ltac:(vm_compute;reflexivity).
Let pin_width : read s C.w_specCore_io_mem_write_memWidth = rd w_io_mem_write_memWidth := HumaRefLinks.sample_output _ _ _ _ Sampled w_io_mem_write_memWidth C.w_specCore_io_mem_write_memWidth ltac:(vm_compute;reflexivity).
Let pin_data : read s C.w_specCore_io_mem_write_data = rd w_io_mem_write_data := HumaRefLinks.sample_output _ _ _ _ Sampled w_io_mem_write_data C.w_specCore_io_mem_write_data ltac:(vm_compute;reflexivity).

Theorem normal_contract inst f x va pa wb p earlier q r flag newer ds older data :
  0 <= inst < 2^32 -> Z.land inst 0x707f = op f -> rd w_inst = bv 32 inst ->
  0 <= x < 2^32 -> rd w__GEN_616 = bv 32 x ->
  rd w_aligned_1 = bv 1 1 -> rd w_translated_1 = bv 1 1 ->
  rd w_dataVA = bv 32 va -> rd w_pa = bv 32 pa ->
  aligned f (pa mod 4) ->
  prefix_ok wb p earlier = true ->
  q = cursor p earlier -> wb q = true ->
  replay 0 (data_step q r flag) (newer ++ ds :: older) data ->
  List.Forall (fun cycle => sd_port q r flag cycle = None) newer ->
  sd_port q r flag ds = Some x ->
  read s C.w_io_mem_write_valid =
    word (Z.b2z (store_valid wb p earlier (Lane true 6 0 q) false false false false)) 1 ->
  read s C.w_io_mem_write_addr = word pa 32 ->
  read s C.w_io_mem_write_memWidth = word (width f) 6 ->
  read s C.w_io_mem_write_data = word data 32 ->
  store_contract s.
Proof.
  intros RI Op Inst RX X A T VA PA Al P Q B Run Quiet Last Dv Da Dw Dd.
  assert (F: sizes f).
  { destruct Al as [[Byte _]|[[Half _]|[Full _]]].
    - left. exact Byte.
    - right. left. exact Half.
    - right. right. exact Full. }
  destruct (translated_store inst f x va pa true true RI Op F Inst RX X A T VA PA)
    as [V [Addr [W D]]].
  apply (ReportStore s wb p earlier q r flag newer ds older data x f pa
           (HumaSettled.sample_data_settled _ _ _ _ Sampled) P Q B Run Quiet Last RX Al Dv Da Dw Dd).
  - exact (eq_trans pin_valid V).
  - exact (eq_trans pin_addr Addr).
  - exact (eq_trans pin_width W).
  - exact (eq_trans pin_data D).
Qed.

Theorem fault_contract inst f x va pa al tr wb p earlier l sup sc pass commit check :
  0 <= inst < 2^32 -> Z.land inst 0x707f = op f -> sizes f -> rd w_inst = bv 32 inst ->
  0 <= x < 2^32 -> rd w__GEN_616 = bv 32 x ->
  rd w_aligned_1 = bv 1 (Z.b2z al) -> rd w_translated_1 = bv 1 (Z.b2z tr) ->
  rd w_dataVA = bv 32 va -> rd w_pa = bv 32 pa -> al && tr = false ->
  read s C.w_io_instCommit_valid = word (Z.b2z commit) 1 ->
  read s C.w__checkInst_T_4 = word (Z.b2z check) 1 ->
  read s C.w_io_mem_write_valid = word (Z.b2z (store_valid wb p earlier l true sup sc pass)) 1 ->
  store_contract s.
Proof.
  intros RI Op F Inst RX X A T VA PA Bad Cmt K D.
  pose proof (proj1 (translated_store inst f x va pa al tr RI Op F Inst RX X A T VA PA)) as V.
  rewrite Bad in V.
  apply (NoStore s wb p earlier l true sup sc pass commit check
    (HumaSettled.sample_settled _ _ _ _ Sampled 59 ltac:(lia)) Cmt K (or_introl eq_refl) D).
  exact (eq_trans pin_valid V).
Qed.
Theorem irq_contract wb p earlier l sup sc pass commit check pending :
  rd w_takeInterrupt = bv 1 1 -> rd w__GEN_17407 = Sret pending ->
  read s C.w_io_instCommit_valid = word (Z.b2z commit) 1 ->
  read s C.w__checkInst_T_4 = word (Z.b2z check) 1 ->
  read s C.w_io_mem_write_valid = word (Z.b2z (store_valid wb p earlier l true sup sc pass)) 1 ->
  store_contract s.
Proof.
  intros Irq Prev Cmt K D.
  apply (NoStore s wb p earlier l true sup sc pass commit check
    (HumaSettled.sample_settled _ _ _ _ Sampled 59 ltac:(lia)) Cmt K (or_introl eq_refl) D).
  exact (eq_trans pin_valid (interrupt_kills_store _ Irq Prev)).
Qed.
(* Other valid instructions, including non-memory traps, do not produce
   store effects. Neither the read-side access kind nor its success matters. *)
Lemma not_store_hits code :
  0 <= code < 2^32 ->
  code <> 0x23 -> code <> 0x1023 -> code <> 0x2023 ->
  rd w__T_391 = bv 32 code ->
  rd w__T_374 = bv 1 0 /\ rd w__T_383 = bv 1 0 /\ rd w__T_392 = bv 1 0.
Proof.
  intros R B H W Code. split; [at_wire items_128 H128 13%nat|split;
     [at_wire items_128 H128 12%nat | at_wire items_128 H128 11%nat]].
  all: rewrite Code.
  - change (bv 1 (Z.b2z (0x23 =? code mod 2^32)) = bv 1 0).
    rewrite (Z.mod_small _ _ R), Z.eqb_sym, (proj2 (Z.eqb_neq _ _) B). reflexivity.
  - change (bv 1 (Z.b2z (0x1023 =? code mod 2^32)) = bv 1 0).
    rewrite (Z.mod_small _ _ R), Z.eqb_sym, (proj2 (Z.eqb_neq _ _) H). reflexivity.
  - change (bv 1 (Z.b2z (0x2023 =? code mod 2^32)) = bv 1 0).
    rewrite (Z.mod_small _ _ R), Z.eqb_sym, (proj2 (Z.eqb_neq _ _) W). reflexivity.
Qed.

Lemma other_enable code (mem ok : bool) :
  0 <= code < 2^32 ->
  code <> 0x23 -> code <> 0x1023 -> code <> 0x2023 ->
  rd w__T_391 = bv 32 code ->
  rd w_dataValid = bv 1 (Z.b2z mem) -> rd w__T_281 = bv 1 (Z.b2z ok) ->
  rd w_io_mem_write_valid = bv 1 0.
Proof.
  intros R B H W Code DV OK.
  destruct (not_store_hits _ R B H W Code) as [SB [SH SW]].
  assert (DS: rd w_dataStore = bv 1 0).
  { at_wire items_133 H133 62%nat. at_wire items_133 H133 61%nat.
    at_wire items_133 H133 60%nat. at_wire items_133 H133 59%nat.
    rewrite SW, SH, SB, Normal, Valid, Fetched. reflexivity. }
  at_wire items_254 H254 30%nat. at_wire items_254 H254 10%nat.
  at_wire items_253 H253 3%nat. at_wire items_252 H252 59%nat.
  rewrite DV, DS, Normal, Valid, OK. destruct mem, ok; reflexivity.
Qed.

Theorem other_contract code mem ok wb p earlier l flush sup sc pass commit check :
  0 <= code < 2^32 ->
  code <> 0x23 -> code <> 0x1023 -> code <> 0x2023 ->
  rd w__T_391 = bv 32 code ->
  rd w_dataValid = bv 1 (Z.b2z mem) -> rd w__T_281 = bv 1 (Z.b2z ok) ->
  read s C.w_io_instCommit_valid = word (Z.b2z commit) 1 ->
  read s C.w__checkInst_T_4 = word (Z.b2z check) 1 ->
  is_store l = false ->
  read s C.w_io_mem_write_valid = word (Z.b2z (store_valid wb p earlier l flush sup sc pass)) 1 ->
  store_contract s.
Proof.
  intros R B H W Code DV OK Cmt K Off D.
  apply (NoStore s wb p earlier l flush sup sc pass commit check
    (HumaSettled.sample_settled _ _ _ _ Sampled 59 ltac:(lia)) Cmt K (or_intror Off) D).
  exact (eq_trans pin_valid (other_enable _ _ _ R B H W Code DV OK)).
Qed.
End Store.
End ReferenceStore.
Print Assumptions ReferenceStore.normal_contract.
Print Assumptions ReferenceStore.fault_contract.
Print Assumptions ReferenceStore.irq_contract.
Print Assumptions ReferenceStore.other_contract.
