(* Operand observations of the pre-slot bank. A single function models both
   reads, including same-cycle forwarding from preceding retired slots. *)
From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaGuard.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Existing Instance HumaGuard.native_vids.
#[local] Existing Instance HumaGuard.native_vidops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.

Local Opaque observer_decls wfind.
Definition pin (s : Sample) := @wfind SZ_sz_ops HumaGuard.native_vids HumaGuard.native_vidops (@hmap_array_ops HumaGuard.native_vids) observer_decls [] (fst (sample_state s)) HMapEmpty.
Definition bits (w x : Z) : trsOk State := Sret (HMapBits (Build_SZ x w false)).
Definition flag (b : bool) := bits 1 (Z.b2z b).

Definition band (x y : trsOk State) : trsOk State :=
  match x,y with
  | Sret (HMapBits i), Sret (HMapBits j) => Sret (HMapBits (binOpFunc VBinBAnd i j))
  | _,_ => Fail TrsFatal
  end.
Lemma band_flag i j : band (flag i) (flag j) = flag (i && j).
Proof. destruct i,j; reflexivity. Qed.
Lemma enabled b (g : State) : flag b = Sret g ->
  sz_is_zero (hbits g) = false -> b = true.
Proof. destruct b; [reflexivity|]. intro E. injection E as <-. discriminate. Qed.
Lemma eq_value w x (v : State) :
  Sret (HMapBits (binOpFunc VBinEq (Build_SZ x w false) (Build_SZ x w false))) = (Sret v : trsOk State) ->
  zof (hbits v) = 1.
Proof.
  intro H. injection H as <-.
  change (Z.b2z (Z.eqb (szNorm (Build_SZ x w false)) (szNorm (Build_SZ x w false))) = 1).
  now rewrite Z.eqb_refl.
Qed.

Section Sources.
Context (s : Sample) (bank : Z -> Z) (a b x y : Z) (r1 r2 valid en : bool).
Hypotheses (zero : bank 0 = 0)
  (A : pin s w_io_writeback_rs1Addr = bits 5 a)
  (B : pin s w_io_writeback_rs2Addr = bits 5 b)
  (D : pin s w_io_writeback_rs1Data = bits 32 (bank a))
  (E : pin s w_io_writeback_rs2Data = bits 32 (bank b))
  (X : pin s w_specCore_io_commit_rs1Addr = bits 5 x)
  (Y : pin s w_specCore_io_commit_rs2Addr = bits 5 y)
  (R : pin s w_specCore_io_commit_readRs1 = flag r1)
  (S : pin s w_specCore_io_commit_readRs2 = flag r2)
  (V : pin s w_io_instCommit_valid = flag valid)
  (N : pin s w__checkInst_T_4 = flag en).
Hypotheses (Z1 : pin s w__T_183 = flag (a =? 0))
  (Z2 : pin s w__T_192 = flag (b =? 0))
  (G1 : pin s w__GEN_242 = flag (valid && r1))
  (G2 : pin s w__GEN_250 = flag (valid && r2))
  (G12 : pin s w__T_203 = flag (r1 && r2 && (x =? y))).
Hypotheses (addr1 : r1 = true -> a = x) (addr2 : r2 = true -> b = y).

Ltac open_monitor :=
  cbv [HumaGuarded assertion_body monitor_446 nth_error guarded_stmt];
  intros guard value Hg He On;
  cbn [evalExpr sv_expr_id CheckerWithAction_Circuit.sv_expr_id] in Hg, He; unfold pin in *.
Lemma source_one_zero : HumaGuarded s 62.
Proof.
  open_monitor.
  rewrite V,R,Z1,N in Hg. rewrite D in He.
  change (band (band (band (flag valid) (flag r1)) (flag (a =? 0))) (flag en) = Sret guard) in Hg.
  rewrite !band_flag in Hg. pose proof (enabled _ _ Hg On) as H.
  rewrite !andb_true_iff in H. destruct H as [[[_ _] Ha] _].
  apply Z.eqb_eq in Ha. rewrite Ha, zero in He. exact (eq_value 32 0 _ He).
Qed.
Lemma source_two_zero : HumaGuarded s 64.
Proof.
  open_monitor.
  rewrite V,S,Z2,N in Hg. rewrite E in He.
  change (band (band (band (flag valid) (flag r2)) (flag (b =? 0))) (flag en) = Sret guard) in Hg.
  rewrite !band_flag in Hg. pose proof (enabled _ _ Hg On) as H.
  rewrite !andb_true_iff in H. destruct H as [[[_ _] Hb] _].
  apply Z.eqb_eq in Hb. rewrite Hb, zero in He. exact (eq_value 32 0 _ He).
Qed.

Lemma source_one_index : HumaGuarded s 63.
Proof.
  open_monitor.
  rewrite G1,N in Hg. rewrite A,X in He.
  change (band (flag (valid && r1)) (flag en) = Sret guard) in Hg.
  rewrite band_flag in Hg. pose proof (enabled _ _ Hg On) as H.
  rewrite !andb_true_iff in H. destruct H as [[_ Hr] _].
  rewrite (addr1 Hr) in He. exact (eq_value 5 x _ He).
Qed.

Lemma source_two_index : HumaGuarded s 65.
Proof.
  open_monitor.
  rewrite G2,N in Hg. rewrite B,Y in He.
  change (band (flag (valid && r2)) (flag en) = Sret guard) in Hg.
  rewrite band_flag in Hg. pose proof (enabled _ _ Hg On) as H.
  rewrite !andb_true_iff in H. destruct H as [[_ Hr] _].
  rewrite (addr2 Hr) in He. exact (eq_value 5 y _ He).
Qed.

Lemma same_source : HumaGuarded s 66.
Proof.
  open_monitor.
  rewrite V,G12,N in Hg. rewrite D,E in He.
  change (band (band (flag valid) (flag (r1 && r2 && (x =? y)))) (flag en) = Sret guard) in Hg.
  rewrite !band_flag in Hg. pose proof (enabled _ _ Hg On) as H.
  rewrite !andb_true_iff in H. destruct H as [[_ [[Hr Hs] Hxy]] _].
  apply Z.eqb_eq in Hxy. rewrite (addr1 Hr), (addr2 Hs), Hxy in He.
  exact (eq_value 32 (bank y) _ He).
Qed.

Theorem read_guarded i : (62 <= i <= 66)%nat -> HumaGuarded s i.
Proof.
  intro Hi. assert (i = 62%nat \/ i = 63%nat \/ i = 64%nat \/ i = 65%nat \/ i = 66%nat) by lia.
  destruct H as [-> | [-> | [-> | [-> | ->]]]].
  - exact source_one_zero.
  - exact source_one_index.
  - exact source_two_zero.
  - exact source_two_index.
  - exact same_source.
Qed.
End Sources.
