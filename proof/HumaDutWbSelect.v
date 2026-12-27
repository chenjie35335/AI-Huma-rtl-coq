From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutWbBase.
Module WbSelect.
Import WbBase PhysicalGuard.
(* Result fields of the reference core in the physical, flattened circuit. *)
Definition next_id (i : Z) := match i with
  | 1 => 100261
  | 2 => 100275
  | 3 => 100285
  | 4 => 100300
  | 5 => 100310
  | 6 => 100319
  | 7 => 100320
  | 8 => 100321
  | 9 => 100322
  | 10 => 100323
  | 11 => 100324
  | 12 => 100325
  | 13 => 100334
  | 14 => 100340
  | 15 => 100351
  | 16 => 100362
  | 17 => 100373
  | 18 => 100384
  | 19 => 100396
  | 20 => 100405
  | 21 => 100407
  | 22 => 100408
  | 23 => 100409
  | 24 => 100415
  | 25 => 100419
  | 26 => 100427
  | 27 => 100428
  | 28 => 100429
  | 29 => 100436
  | 30 => 100452
  | 31 => 100454
  | _ => 100249 end.
Section Selector.
Variables (d st : State).
Hypotheses (C : NS.drivers d st cells) (D : table d st).
Variable a : Z.
Hypotheses (Addr : pin d st 100712 5 a) (Range : 0 <= a < 2^5).
Definition stage i k :=
  valid d st k 32 /\ (1 <= a <= i -> forall v, DutTrace.signal st (next_id a) 32 v -> pin d st k 32 v).

Lemma advance i b t f k p n q m h j :
  stage (i-1) f -> 0 <= i < 2^5 -> next_id i = t ->
  row_at cells p n = Some (eqn b (test (RV.lit 5 i) (node 100712))) ->
  row_at cells q m = Some (mux32 k b t f) ->
  typed_word h j t 32 -> stage i k.
Proof.
  intros [[y [Y F]] IH] I L E M T.
  destruct (word _ _ D _ _ _ _ T) as [x [X V]].
  pose proof (match_address _ _ C D _ _ _ _ _ E I Range Addr) as B.
  pose proof (choose _ _ C D _ _ _ _ _ _ _ _ _ M B X Y V F) as U.
  split.
  - exists (if i =? a then x else y). split; [destruct (i =? a); assumption|exact U].
  - intros R z H. destruct (i =? a) eqn:Q.
    + apply Z.eqb_eq in Q. rewrite <- Q,L in H.
      destruct H as [_ H]. pose proof (observed_pin _ _ _ _ _ V) as W. rewrite H in W. now injection W as ->.
    + apply Z.eqb_neq in Q. pose proof (IH ltac:(lia) z H) as W.
      unfold pin in F,W. rewrite F in W. now injection W as ->.
Qed.

Theorem post_value : a <> 0 -> forall v,
  DutTrace.signal st (next_id a) 32 v -> pin d st 208363 32 v.
Proof.
  intro N. assert (S0 : stage 0 100249).
  { split; [exact (word _ _ D 846%nat 129%nat _ _ ltac:(vm_compute;auto))|lia]. }
  pose proof (advance 1 207961 100261 100249 207963 843%nat 480%nat 846%nat 161%nat 846%nat 130%nat
    S0 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as S1.
  pose proof (advance 2 207968 100275 207963 207977 843%nat 481%nat 846%nat 162%nat 846%nat 131%nat
    S1 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as S2.
  pose proof (advance 3 207986 100285 207977 207987 843%nat 482%nat 846%nat 163%nat 846%nat 132%nat
    S2 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as S3.
  pose proof (advance 4 207997 100300 207987 208008 843%nat 483%nat 846%nat 164%nat 846%nat 133%nat
    S3 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as S4.
  pose proof (advance 5 208011 100310 208008 208012 843%nat 484%nat 846%nat 165%nat 846%nat 134%nat
    S4 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as S5.
  pose proof (advance 6 208027 100319 208012 208033 843%nat 485%nat 846%nat 166%nat 846%nat 135%nat
    S5 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as S6.
  pose proof (advance 7 208035 100320 208033 208040 843%nat 486%nat 846%nat 167%nat 846%nat 136%nat
    S6 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as S7.
  pose proof (advance 8 208056 100321 208040 208058 843%nat 487%nat 846%nat 168%nat 846%nat 137%nat
    S7 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as S8.
  pose proof (advance 9 208061 100322 208058 208066 843%nat 488%nat 846%nat 169%nat 846%nat 138%nat
    S8 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as S9.
  pose proof (advance 10 208080 100323 208066 208082 843%nat 489%nat 846%nat 170%nat 846%nat 139%nat
    S9 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as S10.
  pose proof (advance 11 208087 100324 208082 208096 843%nat 490%nat 846%nat 171%nat 846%nat 140%nat
    S10 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as S11.
  pose proof (advance 12 208105 100325 208096 208106 843%nat 491%nat 846%nat 172%nat 846%nat 141%nat
    S11 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as S12.
  pose proof (advance 13 208115 100334 208106 208126 843%nat 492%nat 846%nat 173%nat 846%nat 142%nat
    S12 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as S13.
  pose proof (advance 14 208129 100340 208126 208130 843%nat 493%nat 846%nat 174%nat 846%nat 143%nat
    S13 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as S14.
  pose proof (advance 15 208145 100351 208130 208151 843%nat 494%nat 846%nat 175%nat 846%nat 144%nat
    S14 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as S15.
  pose proof (advance 16 208153 100362 208151 208158 843%nat 495%nat 846%nat 176%nat 846%nat 145%nat
    S15 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as S16.
  pose proof (advance 17 208174 100373 208158 208176 843%nat 496%nat 846%nat 177%nat 846%nat 146%nat
    S16 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as S17.
  pose proof (advance 18 208179 100384 208176 208184 843%nat 497%nat 846%nat 178%nat 846%nat 147%nat
    S17 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as S18.
  pose proof (advance 19 208198 100396 208184 208200 843%nat 498%nat 846%nat 179%nat 846%nat 148%nat
    S18 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as S19.
  pose proof (advance 20 208205 100405 208200 208214 843%nat 499%nat 846%nat 180%nat 846%nat 149%nat
    S19 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as S20.
  pose proof (advance 21 208223 100407 208214 208224 843%nat 500%nat 846%nat 181%nat 846%nat 150%nat
    S20 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as S21.
  pose proof (advance 22 208233 100408 208224 208244 843%nat 501%nat 846%nat 182%nat 846%nat 151%nat
    S21 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as S22.
  pose proof (advance 23 208247 100409 208244 208248 843%nat 502%nat 846%nat 183%nat 846%nat 152%nat
    S22 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as S23.
  pose proof (advance 24 208263 100415 208248 208269 843%nat 503%nat 846%nat 184%nat 846%nat 153%nat
    S23 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as S24.
  pose proof (advance 25 208271 100419 208269 208276 843%nat 504%nat 846%nat 185%nat 846%nat 154%nat
    S24 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as S25.
  pose proof (advance 26 208292 100427 208276 208294 843%nat 505%nat 846%nat 186%nat 846%nat 155%nat
    S25 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as S26.
  pose proof (advance 27 208297 100428 208294 208302 843%nat 506%nat 846%nat 187%nat 846%nat 156%nat
    S26 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as S27.
  pose proof (advance 28 208316 100429 208302 208318 843%nat 507%nat 846%nat 188%nat 846%nat 157%nat
    S27 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as S28.
  pose proof (advance 29 208323 100436 208318 208332 843%nat 508%nat 846%nat 189%nat 846%nat 158%nat
    S28 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as S29.
  pose proof (advance 30 208341 100452 208332 208343 843%nat 509%nat 846%nat 190%nat 846%nat 159%nat
    S29 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as S30.
  pose proof (advance 31 208352 100454 208343 208363 843%nat 510%nat 846%nat 191%nat 846%nat 160%nat
    S30 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as S31.
  exact (proj2 S31 ltac:(change (0 <= a < 32) in Range; lia)).
Qed.
End Selector.
End WbSelect.
