(* Reduce all five read assertions to slot wiring, the reference decoder
   and settling of six actual assignments from the generated checker. *)
From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaGuard HumaStoreChecker HumaRead.
Import ListNotations CheckerWithAction_Circuit.
Local Open Scope Z_scope.
#[local] Existing Instance native_vids.
#[local] Existing Instance native_vidops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Opaque observer_decls wfind.

Definition source_settled (s : Sample) :=
  forall n, (11 <= n <= 14 \/ 61 <= n <= 62)%nat -> settled s n.

Definition source_contract (s : Sample) :=
  exists (bank : Z -> Z) (a b x y : Z) (r1 r2 valid en : bool),
  bank 0 = 0 /\
  0 <= a < 32 /\ 0 <= b < 32 /\ 0 <= x < 32 /\ 0 <= y < 32 /\
  read s w_io_writeback_rs1Addr = bits 5 a /\
  read s w_io_writeback_rs2Addr = bits 5 b /\
  read s w_io_writeback_rs1Data = bits 32 (bank a) /\
  read s w_io_writeback_rs2Data = bits 32 (bank b) /\
  read s w_specCore_io_commit_rs1Addr = bits 5 x /\
  read s w_specCore_io_commit_rs2Addr = bits 5 y /\
  read s w_specCore_io_commit_readRs1 = flag r1 /\
  read s w_specCore_io_commit_readRs2 = flag r2 /\
  read s w_io_instCommit_valid = flag valid /\
  read s w__checkInst_T_4 = flag en /\
  (r1 = true -> a = x) /\ (r2 = true -> b = y).

Theorem source_guards s i :
  source_settled s -> source_contract s -> (62 <= i <= 66)%nat -> HumaGuarded s i.
Proof.
  intros H (bank & a & b & x & y & r1 & r2 & valid & en &
    Z0 & Ra & Rb & Rx & Ry & A & B & D & E & X & Y & R & S & V & N & I & J) Hi.
  apply (read_guarded s bank a b x y r1 r2 valid en Z0 A B D E X Y R S V N);
    [ | | | | |exact I|exact J|exact Hi].
  - unfold read in A. change (read s w__T_183 = flag (a =? 0)). unfold read.
    connector H 11%nat C. rewrite C, A.
    change (flag (a mod 32 =? 0) = flag (a =? 0)). now rewrite Z.mod_small.
  - unfold read in B. change (read s w__T_192 = flag (b =? 0)). unfold read.
    connector H 12%nat C. rewrite C, B.
    change (flag (b mod 32 =? 0) = flag (b =? 0)). now rewrite Z.mod_small.
  - unfold read in V, R. change (read s w__GEN_242 = flag (valid && r1)). unfold read.
    connector H 61%nat C. rewrite C, V, R. exact (band_flag valid r1).
  - unfold read in V, S. change (read s w__GEN_250 = flag (valid && r2)). unfold read.
    connector H 62%nat C. rewrite C, V, S. exact (band_flag valid r2).
  - unfold read in X, Y, R, S. change (read s w__T_203 = flag (r1 && r2 && (x =? y))). unfold read.
    connector H 13%nat C. connector H 14%nat F. rewrite F, R, S, C, X, Y.
    change (band (band (flag r1) (flag r2)) (flag (x mod 32 =? y mod 32)) =
            flag (r1 && r2 && (x =? y))).
    rewrite (Z.mod_small x 32 Rx), (Z.mod_small y 32 Ry).
    rewrite (band_flag r1 r2). exact (band_flag _ _).
Qed.
