(* The addresses of the architectural source operands come from the ROB
   instruction. The independent reference decoder uses the two fetch
   parcels from the same selected checker sample. *)
From Coq Require Import List ZArith Bool Lia.
From coqutil.Z Require Import BitOps.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaGuard HumaGpr HumaCsrChecker HumaDecodeRead
  HumaDecodeFetch HumaRead HumaReadPins HumaStoreChecker HumaFence
  HumaFenceDecode HumaFetchChecker HumaSelectedChecker.
From Huma Require HumaRefInputLinks HumaRefLinks HumaRefFields HumaRefSettled HumaAllWires HumaLaneSettled.
Import ListNotations RiscvTrans_Circuit.
#[local] Existing Instance HumaCsrChecker.vids.
#[local] Existing Instance HumaCsrChecker.vops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Opaque wfind observer_decls RiscvTrans_Verification.generated_decls.
Local Open Scope nat_scope.

Section Ref.
Context (decls : Decls) (fs : Funcs) (pos : hpath) (iw : IFW) (updates : NW).
Let rd := wfind decls pos iw updates.
Let ev := evalExpr decls fs pos iw updates.
Hypothesis settled : decode_settled decls fs pos iw updates.

Ltac source_net b i H :=
  let block := eval cbv [nth blocks app] in (nth b blocks items_0) in
  let item := eval cbv [item_at block] in (item_at i block) in
  lazymatch item with
  | Some (VModuleItemNonPort (VNonPortModuleOrGenerateItem (VModuleOrGenerateItemCommon
    (VModuleCommonItemContAssign (VContAssignNet (VAssignsOne (VAssignO (sv_expr_id ?x) ?e))))))) =>
      pose proof (settled b i x e eq_refl) as H; change (rd x = ev e) in H
  end.

Lemma reads_issued :
  active (rd w_io_commit_readRs1) = true \/ active (rd w_io_commit_readRs2) = true ->
  issued decls pos iw updates.
Proof.
  source_net 255 51 A. source_net 255 53 B.
  source_net 253 57 C. source_net 253 59 D.
  source_net 252 40 E. source_net 252 42 F.
  rewrite A,B. intros [H|H]; apply mux_active in H;
    cbn [evalExpr sv_expr_id] in H; fold rd in H;
    destruct (active (rd w_takeInterrupt)) eqn:T; try discriminate.
  - change (active (rd w__GEN_17126) = true) in H. rewrite C in H. apply both_active in H as [V H].
    change (active (rd w__GEN_16695) = true) in H. rewrite E in H.
    apply both_active in H as [G H]. exact (conj T (conj V G)).
  - change (active (rd w__GEN_17132) = true) in H. rewrite D in H. apply both_active in H as [V H].
    change (active (rd w__GEN_16701) = true) in H. rewrite F in H.
    apply both_active in H as [G H]. exact (conj T (conj V G)).
Qed.

Lemma issued_parcels valid irq first high :
  rd w_io_valid = flag valid -> rd w_takeInterrupt = flag irq ->
  rd w_firstOK = flag first -> rd w_needHigh = flag high ->
  issued decls pos iw updates ->
  valid = true /\ rd w_io_fetch_0_valid = flag true /\ rd w_io_fetch_1_valid = flag true.
Proof.
  intros V I L H [No [Yes Fetch]].
  fold rd in Yes,No,Fetch. rewrite V in Yes. rewrite I in No.
  destruct valid; [|discriminate]. destruct irq; [discriminate|].
  source_net 128 5 F. rewrite F in Fetch. apply mux_active in Fetch.
  lazymatch type of Fetch with (if ?c then _ else _) => destruct c; [discriminate|] end.
  apply both_active in Fetch as [A B].
  change (active (rd w_firstOK) = true) in A.
  change (active (rd w_needHigh) = true) in B.
  rewrite L in A. rewrite H in B.
  destruct first; [|discriminate]. destruct high; [|discriminate].
  source_net 253 17 Low. source_net 253 20 High.
  source_net 254 21 OutL. source_net 254 23 OutH.
  unfold ev in Low,High,OutL,OutH.
  cbn [evalExpr sv_expr_id sfbits evalPriLiteral] in Low,High,OutL,OutH.
  fold rd in Low,High,OutL,OutH.
  rewrite OutL,OutH,I,Low,High,V,L,H. repeat split.
Qed.
End Ref.

Import CheckerWithAction_Circuit.
Local Open Scope Z_scope.

Definition ref_state (s : Sample) := fst (RiscvTrans_Verification.sample_state (sample_child_1077 s)).
Definition ref_pin (s : Sample) := wfind RiscvTrans_Verification.generated_decls [] (ref_state s) HMapEmpty.
Definition read_bank irq pre post rat older r :=
  Z.of_N (HumaGpr.after irq pre post rat older (Z.to_N r)).
Definition index1 inst := bitSlice (inst mod 2^32) 15 20.
Definition index2 inst := bitSlice (inst mod 2^32) 20 25.

(* Huma action wrapper. The same before-slot bank supplies both ports.
   Slot zero has no older slots. Later slots use newest-first prefixes. *)
Definition dut_reads s irq pre post rat older :=
  forall inst, pin s w_io_instCommit_inst = bits 32 inst ->
    pin s w_io_writeback_rs1Addr = bits 5 (index1 inst) /\
    pin s w_io_writeback_rs2Addr = bits 5 (index2 inst) /\
    pin s w_io_writeback_rs1Data = bits 32 (read_bank irq pre post rat older (index1 inst)) /\
    pin s w_io_writeback_rs2Data = bits 32 (read_bank irq pre post rat older (index2 inst)).

(* Structural binding and definedness obligations. Both the child and its
   parent are read before the edge in one CheckerWithAction sample. *)
Record read_binding (s : Sample) : Prop := {
  low_ok : pin s w_io_fetch_0_fault = flag false;
  high_ok : pin s w_io_fetch_1_fault = flag false
}.

Section Integration.
Context (s : Sample) (B : read_binding s).
Context (children : Children) (ins regs : State) (Run : generated_sample children ins regs s).
Ltac fetch_glue_at n H :=
  pose proof (HumaAllWires.sample_fetch_glue _ _ _ _ Run n (ltac:(cbn [In]; repeat first [left; reflexivity | right]))) as H;
  cbv [fence_settled fence_net CheckerWithAction_Circuit.items_11
      CheckerWithAction_Circuit.sv_expr_id] in H;
  cbn [evalExpr] in H.

Lemma parcel_inputs raw :
  pin s w_io_fetch_0_data = bits 16 (bitSlice (raw mod 2^32) 0 16) ->
  pin s w_io_fetch_1_data = bits 16 (bitSlice (raw mod 2^32) 16 32) ->
  fetched_word RiscvTrans_Verification.generated_decls [] (ref_state s) HMapEmpty raw.
Proof.
  intros L H. fetch_glue_at 7%nat G. fetch_glue_at 9%nat J.
  change (pin s w_specCore_io_fetch_0_data = pin s w_io_fetch_0_data) in G.
  change (pin s w_specCore_io_fetch_1_data = pin s w_io_fetch_1_data) in J.
  change (ref_pin s RiscvTrans_Circuit.w_io_fetch_0_data = bits 16 (bitSlice (raw mod 2^32) 0 16) /\
          ref_pin s RiscvTrans_Circuit.w_io_fetch_1_data = bits 16 (bitSlice (raw mod 2^32) 16 32)).
  split.
  - exact (eq_trans (HumaRefInputLinks.sample_in_low _ _ _ _ Run) (eq_trans G L)).
  - exact (eq_trans (HumaRefInputLinks.sample_in_high _ _ _ _ Run) (eq_trans J H)).
Qed.

Lemma read_complete valid complete :
  pin s w_io_instCommit_valid = flag valid ->
  pin s w_checkInst_complete = flag complete ->
  (active (ref_pin s RiscvTrans_Circuit.w_io_commit_readRs1) = true \/
   active (ref_pin s RiscvTrans_Circuit.w_io_commit_readRs2) = true) ->
  valid = true /\ complete = true.
Proof.
  intros V C Read. fetch_glue_at 5%nat VI.
  change (pin s w_specCore_io_valid = pin s w_io_instCommit_valid) in VI.
  assert (Valid : ref_pin s RiscvTrans_Circuit.w_io_valid = flag valid)
    by exact (eq_trans (HumaRefInputLinks.sample_valid_link _ _ _ _ Run) (eq_trans VI V)).
  destruct (HumaRefFields.sample_ref_flags _ _ _ _ Run) as (irq & first & high & N & L & H).
  pose proof (HumaRefSettled.checker_sample_decode _ _ _ _ Run) as Stable.
  pose proof (reads_issued _ _ _ _ _ Stable Read) as Go.
  destruct (issued_parcels _ _ _ _ _ Stable _ _ _ _ Valid N L H Go) as [E [Lo Hi]].
  split; [exact E|].
  fetch_glue_at 1%nat J. fetch_glue_at 3%nat K.
  change (pin s w_io_fetch_0_valid = pin s w_specCore_io_fetch_0_valid) in J.
  change (pin s w_io_fetch_1_valid = pin s w_specCore_io_fetch_1_valid) in K.
  assert (F0 : pin s w_io_fetch_0_valid = flag true)
    by (rewrite J, (HumaRefLinks.sample_out_low _ _ _ _ Run); exact Lo).
  assert (F1 : pin s w_io_fetch_1_valid = flag true)
    by (rewrite K, (HumaRefLinks.sample_out_high _ _ _ _ Run); exact Hi).
  pose proof (HumaLaneSettled.sample_fence_settled _ _ _ _ Run 30%nat ltac:(lia)) as G.
  cbv [fence_settled fence_net CheckerWithAction_Circuit.items_8
      CheckerWithAction_Circuit.sv_expr_id] in G.
  cbn [evalExpr] in G.
  pose proof (low_ok s B) as A0. pose proof (high_ok s B) as A1.
  unfold pin in G,C,F0,F1,A0,A1.
  rewrite F0,F1,A0,A1 in G. rewrite G in C.
  change (flag true = flag complete) in C. destruct complete; [reflexivity|discriminate C].
Qed.

Lemma operand_ranges inst :
  0 <= index1 inst < 32 /\ 0 <= index2 inst < 32.
Proof.
  unfold index1, index2. rewrite !bitSlice_alt by lia. unfold bitSlice'.
  split; apply Z.mod_pos_bound; easy.
Qed.

Theorem read_decode_contract irq pre post rat older :
  fetch_contract s -> dut_reads s irq pre post rat older -> source_contract s.
Proof.
  intros (valid & running & complete & incoming & fault & base & lane & pc & ppn & raw & inst & path &
          V & N & R & C & G & Ins & Lo & Hi & D & P & F & A & Word & Line & Walk) Dut.
  destruct (Dut inst Ins) as [A1 [A2 [D1 D2]]].
  destruct (HumaRefFields.sample_ref_operands _ _ _ _ Run) as (x & y & r1 & r2 & X & Y & Addr1 & Addr2 & R1 & R2).
  change (ref_pin s RiscvTrans_Circuit.w_io_commit_readRs1 = flag r1) in R1.
  change (ref_pin s RiscvTrans_Circuit.w_io_commit_readRs2 = flag r2) in R2.
  change (ref_pin s RiscvTrans_Circuit.w_io_commit_rs1Addr = bits 5 x) in Addr1.
  change (ref_pin s RiscvTrans_Circuit.w_io_commit_rs2Addr = bits 5 y) in Addr2.
  pose proof (parcel_inputs raw Lo Hi) as Fetch.
  pose proof (HumaRefSettled.checker_sample_decode _ _ _ _ Run) as Stable.
  destruct (operand_ranges inst) as [L1 L2].
  exists (read_bank irq pre post rat older), (index1 inst), (index2 inst), x, y, r1, r2, valid, running.
  split.
  { unfold read_bank. change (Z.of_N (HumaGpr.after irq pre post rat older 0) = 0).
    now rewrite HumaGpr.after_x0. }
  do 4 (split; [assumption|]).
  split; [exact A1|]. split; [exact A2|]. split; [exact D1|]. split; [exact D2|].
  split; [exact (eq_trans (HumaRefLinks.sample_out_a1 _ _ _ _ Run) Addr1)|].
  split; [exact (eq_trans (HumaRefLinks.sample_out_a2 _ _ _ _ Run) Addr2)|].
  split; [exact (eq_trans (HumaRefLinks.sample_out_r1 _ _ _ _ Run) R1)|].
  split; [exact (eq_trans (HumaRefLinks.sample_out_r2 _ _ _ _ Run) R2)|].
  split; [exact V|]. split; [exact N|].
  split.
  - intros ->.
    assert (On : active (ref_pin s RiscvTrans_Circuit.w_io_commit_readRs1) = true)
      by (rewrite R1; reflexivity).
    destruct (read_complete _ _ V C (or_introl On)) as [Live Done].
    pose proof (decode_rs1_fetch _ _ _ _ _ Stable raw _ Fetch On Addr1) as E.
    change (ref_pin s RiscvTrans_Circuit.w_io_commit_rs1Addr = bits 5 (index1 raw)) in E.
    rewrite Addr1 in E. rewrite (Word Live Done). injection E as E. now symmetry.
  - intros ->.
    assert (On : active (ref_pin s RiscvTrans_Circuit.w_io_commit_readRs2) = true)
      by (rewrite R2; reflexivity).
    destruct (read_complete _ _ V C (or_intror On)) as [Live Done].
    pose proof (decode_rs2_fetch _ _ _ _ _ Stable raw _ Fetch On Addr2) as E.
    change (ref_pin s RiscvTrans_Circuit.w_io_commit_rs2Addr = bits 5 (index2 raw)) in E.
    rewrite Addr2 in E. rewrite (Word Live Done). injection E as E. now symmetry.
Qed.
End Integration.

Theorem read_decode_assertions children inputs registers s irq pre post rat older :
  generated_sample children inputs registers s ->
  read_binding s -> fetch_contract s ->
  dut_reads s irq pre post rat older ->
  property_62 s /\ property_63 s /\ property_64 s /\ property_65 s /\ property_66 s.
Proof.
  intros SampleOK B F D.
  pose proof (HumaLaneSettled.sample_source_settled _ _ _ _ SampleOK) as W.
  pose proof (read_decode_contract s B _ _ _ SampleOK _ _ _ _ _ F D) as Contract.
  pose proof (fun i (H : (62 <= i <= 66)%nat) =>
    selected_sample_bridge children inputs registers s i SampleOK ltac:(lia)
      (source_guards s i W Contract H)) as P.
  exact (conj (P 62%nat ltac:(lia)) (conj (P 63%nat ltac:(lia))
    (conj (P 64%nat ltac:(lia)) (conj (P 65%nat ltac:(lia)) (P 66%nat ltac:(lia)))))).
Qed.
