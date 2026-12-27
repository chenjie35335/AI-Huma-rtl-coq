(* Checker.scala:151,152,158,159. The I$ reports a group base and
   translated page before the ROB rewrites diag_val. A successful
   translation is required even for a later synchronous data exception. *)
From Coq Require Import List ZArith Bool Lia.
From coqutil.Z Require Import BitOps.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaGuard HumaRead HumaFence.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Existing Instance HumaGuard.native_vids.
#[local] Existing Instance HumaGuard.native_vidops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Opaque observer_decls wfind.

(* In g_word, a valid lane has not run past the last word of a
   64-byte cache line, hence cannot change the translated page. *)
Lemma fetch_offset base lane :
  0 <= lane -> base mod 64 + 4 * lane < 64 ->
  (base + 4 * lane) mod 4096 = base mod 4096 + 4 * lane.
Proof.
  intros Hlane Hline.
  assert (H : (base mod 4096) mod 64 = base mod 64).
  { symmetry. apply Znumtheory.Zmod_div_mod; try lia. exists 64. reflexivity. }
  pose proof (Z.div_mod (base mod 4096) 64 ltac:(lia)).
  pose proof (Z.mod_pos_bound base 4096 ltac:(lia)).
  rewrite <- Z.add_mod_idemp_l by lia.
  apply Z.mod_small. pose proof (Z.mod_pos_bound base 64 ltac:(lia)). lia.
Qed.

(* The reference combines raw(29,20) with pc(21,0) on a megapage.
   The I-cache stores only the PPN for its request address. A shared
   leaf PTE may come from an earlier ITLB hit at a different VPN[0]. *)
Inductive FetchPath :=
| FetchFault | FetchBare | Fetch4K (pte : Z) | Fetch4M (pte : Z).

Definition fetch_ok (irq : bool) (path : FetchPath) :=
  match path with FetchFault => false | _ => negb irq end.
Definition fetch_address (pc : Z) (path : FetchPath) :=
  match path with
  | FetchFault => 0
  | FetchBare => pc
  | Fetch4K p => (p / 1024 mod 1048576) * 4096 + pc mod 4096
  | Fetch4M p => (p / 1048576 mod 1024) * 4194304 + pc mod 4194304
  end.

Definition fetch_page base (fault : bool) ppn path :=
  match path with
  | FetchFault => fault = true
  | FetchBare => fault = false /\ ppn = base / 4096
  | Fetch4K p => fault = false /\ ppn = p / 1024 mod 1048576
  | Fetch4M p => fault = false /\
      ppn = (p / 1048576 mod 1024) * 1024 + (base / 4096) mod 1024
  end.

Lemma fetch_page_ok base fault ppn path :
  fetch_page base fault ppn path -> negb fault = fetch_ok false path.
Proof.
  destruct path; cbn; intros H.
  { rewrite H. reflexivity. }
  all: rewrite (proj1 H); reflexivity.
Qed.

Lemma fetch_page_pa base lane fault ppn path :
  0 <= lane -> base mod 64 + 4 * lane < 64 ->
  fetch_ok false path = true -> fetch_page base fault ppn path ->
  ppn * 4096 + (base + 4 * lane) mod 4096 = fetch_address (base + 4 * lane) path.
Proof.
  intros Hl Hline Hok H.
  destruct path; [discriminate| | |]; destruct H as [_ ->]; unfold fetch_address.
  - rewrite fetch_offset by assumption. pose proof (Z.div_mod base 4096 ltac:(lia)). lia.
  - reflexivity.
  - pose proof (Z.div_mod base 4096 ltac:(lia)).
    pose proof (Z.div_mod (base / 4096) 1024 ltac:(lia)).
    pose proof (Z.mod_pos_bound (base / 4096) 1024 ltac:(lia)).
    pose proof (Z.mod_pos_bound (base + 4 * lane) 4096 ltac:(lia)).
    rewrite fetch_offset in * by assumption.
    assert (E : (base + 4 * lane) mod 4194304 =
              (base / 4096 mod 1024) * 4096 + (base mod 4096 + 4 * lane)).
    { symmetry. apply Z.mod_unique with (base / 4096 / 1024); lia. }
    rewrite E. lia.
Qed.

Definition fetch_contract (s : Sample) :=
  exists (valid running complete irq fault : bool)
         (base lane pc ppn raw inst : Z) (path : FetchPath),
  pin s w_io_instCommit_valid = flag valid /\
  pin s w__checkInst_T_4 = flag running /\
  pin s w_reset = flag (negb running) /\
  pin s w_checkInst_complete = flag complete /\
  fence_settled s CheckerWithAction_Circuit.items_8 31 /\
  pin s w_io_instCommit_inst = bits 32 inst /\
  pin s w_io_fetch_0_data = bits 16 (bitSlice (raw mod 2^32) 0 16) /\
  pin s w_io_fetch_1_data = bits 16 (bitSlice (raw mod 2^32) 16 32) /\
  pin s w_io_fetchPA_valid = flag (valid && negb irq && negb fault) /\
  pin s w_io_fetchPA_bits = bits 32 (ppn * 4096 + (base + 4 * lane) mod 4096) /\
  pin s w_specCore_io_fetchValid = flag (valid && fetch_ok irq path) /\
  (valid = true -> fetch_ok irq path = true ->
     pin s w_specCore_io_iFetchpc = bits 32 (fetch_address pc path)) /\
  (* Obligations from the instruction FIFO, FTQ and ROB histories. *)
  (valid = true -> complete = true -> inst = raw) /\
  (valid = true -> pc = base + 4 * lane /\ 0 <= lane /\ base mod 64 + 4 * lane < 64) /\
  (* ITLB response versus the PTEs used to generate it. The IRQ case
     has no reference fetch and puts no constraints on that path. *)
  (valid = true -> irq = false -> fetch_page base fault ppn path).

Lemma fetch_complete_net s valid complete :
  pin s w_io_instCommit_valid = flag valid ->
  pin s w_checkInst_complete = flag complete ->
  fence_settled s CheckerWithAction_Circuit.items_8 31 ->
  pin s w__checkInst_T = flag (valid && complete).
Proof.
  intros V C G.
  cbv [fence_settled fence_net CheckerWithAction_Circuit.items_8 CheckerWithAction_Circuit.sv_expr_id] in G.
  cbn [evalExpr] in G. unfold pin in *.
  change (pin s CheckerWithAction_Circuit.w__checkInst_T = flag (valid && complete)).
  unfold pin. rewrite G.
  change (pin s CheckerWithAction_Circuit.w_io_instCommit_valid = flag valid) in V.
  change (pin s CheckerWithAction_Circuit.w_checkInst_complete = flag complete) in C.
  unfold pin in V,C. rewrite V,C. exact (band_flag _ _).
Qed.

Ltac open_fetch :=
  cbv [HumaGuarded assertion_body monitor_446 nth_error guarded_stmt];
  intros guard value Hg He On;
  cbn [evalExpr sv_expr_id CheckerWithAction_Circuit.sv_expr_id] in Hg, He;
  unfold pin in *.

Theorem fetch_guards s i : fetch_contract s ->
  (i = 0 \/ i = 1 \/ i = 10 \/ i = 11)%nat -> HumaGuarded s i.
Proof.
  intros (valid & running & complete & irq & fault & base & lane & pc & ppn & raw & inst & path &
          V & N & R & C & G & I & Lo & Hi & D & P & F & A & Word & Line & Walk) H.
  pose proof (fetch_complete_net s valid complete V C G) as T.
  destruct H as [-> | [-> | [-> | ->]]]; open_fetch.
  - rewrite T,R in Hg. rewrite I,Lo in He.
    assert (valid && complete = true) as Done.
    { destruct (valid && complete), running; try reflexivity;
      injection Hg as <-; discriminate. }
    apply andb_true_iff in Done as [Hv Hc].
    rewrite (Word Hv Hc) in He.
    exact (eq_value 16 (bitSlice (raw mod 2^32) 0 16) _ He).
  - rewrite T,N in Hg. rewrite I,Hi in He.
    change (band (flag (valid && complete)) (flag running) = Sret guard) in Hg.
    rewrite band_flag in Hg. pose proof (enabled _ _ Hg On) as Done.
    rewrite !andb_true_iff in Done. destruct Done as [[Hv Hc] _].
    rewrite (Word Hv Hc) in He.
    exact (eq_value 16 (bitSlice (raw mod 2^32) 16 32) _ He).
  - rewrite V,N in Hg. rewrite D,F in He.
    change (band (flag valid) (flag running) = Sret guard) in Hg.
    rewrite band_flag in Hg. pose proof (enabled _ _ Hg On) as Done.
    apply andb_true_iff in Done as [Hv _].
    assert (valid && negb irq && negb fault = valid && fetch_ok irq path) as Eq.
    { destruct irq; [destruct path; now rewrite Hv|].
      rewrite (fetch_page_ok _ _ _ _ (Walk Hv eq_refl)). now rewrite Hv. }
    rewrite Eq in He. exact (eq_value 1 (Z.b2z (valid && fetch_ok irq path)) _ He).
  - rewrite V,F,N in Hg.
    change (band (band (flag valid) (flag (valid && fetch_ok irq path)))
                 (flag running) = Sret guard) in Hg.
    rewrite !band_flag in Hg. pose proof (enabled _ _ Hg On) as Done.
    rewrite !andb_true_iff in Done. destruct Done as [[Hv [_ Hok]] _].
    rewrite P, (A Hv Hok) in He.
    destruct (Line Hv) as [Epc [Hl Hline]].
    destruct irq; [destruct path; discriminate|].
    rewrite Epc, (fetch_page_pa base lane fault ppn path Hl Hline Hok (Walk Hv eq_refl)) in He.
    exact (eq_value 32 (fetch_address (base + 4 * lane) path) _ He).
Qed.
