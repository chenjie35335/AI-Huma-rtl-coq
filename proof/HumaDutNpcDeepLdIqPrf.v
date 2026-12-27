From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutStore.
Import NativeStore.
From Huma Require Import HumaDutBus.
Import Bus.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

Local Open Scope Z_scope.

From Huma Require Import HumaDutReadZero.

Local Open Scope Z_scope.

Import Bus.
Local Open Scope Z_scope.
From Huma Require Import HumaDutPrfBank HumaDutPrfPort.
Import Bus.
Local Open Scope Z_scope.
From Huma Require Import HumaNative HumaDutResultCheck HumaDutResult.
Module NpcDeepLdIqPrf.
Import ReadZero.
Record path:=Path { arg:link; unused:link; zero:link; blank:link; index8:link; legal:link; shift:link; mid:link; bank:link; fill1:link; fill2:link; byp:link; src:link; res:link; junk:link; masked:link; outp:link }.
(* Six integer issue ports followed by the two branch ports for each source. *)
Definition paths:=[
   (Path (L 16304 395 28) (L 45081 402 305) (L 45082 402 306) (L 45083 405 72) (L 44688 402 262) (L 44689 405 27) (L 44690 405 28) (L 44691 407 365) (L 44692 415 20) (L 362184 0 22) (L 362185 0 23) (L 45086 508 487) (L 45087 644 152) (L 333942 648 477) (L 383066 9 202) (L 333943 649 554) (L 333944 650 789));
   (Path (L 16463 418 14) (L 45274 419 671) (L 45275 419 672) (L 45276 425 172) (L 44693 419 628) (L 44694 425 127) (L 44695 425 128) (L 44696 428 110) (L 44697 433 13) (L 362186 0 24) (L 362187 0 25) (L 45279 508 488) (L 45280 644 153) (L 333929 648 478) (L 383064 9 200) (L 333930 649 555) (L 333931 650 790));
   (Path (L 16623 439 474) (L 45467 442 244) (L 45468 442 245) (L 45469 446 44) (L 44698 442 201) (L 44699 445 907) (L 44700 446 0) (L 44701 448 224) (L 44702 451 593) (L 362188 0 26) (L 362189 0 27) (L 45472 508 489) (L 45473 644 154) (L 333692 648 479) (L 382913 9 49) (L 333693 649 556) (L 333694 650 791));
   (Path (L 16780 454 354) (L 45663 456 309) (L 45665 456 310) (L 45666 458 44) (L 44703 456 266) (L 44704 457 957) (L 44705 458 0) (L 44706 461 205) (L 44707 465 23) (L 362190 0 28) (L 362191 0 29) (L 45669 508 490) (L 45670 644 155) (L 333605 648 480) (L 382876 9 12) (L 333606 649 557) (L 333607 650 792));
   (Path (L 16937 470 689) (L 45860 473 123) (L 45861 473 124) (L 45862 475 42) (L 44708 473 80) (L 44709 474 883) (L 44711 474 884) (L 44712 477 122) (L 44713 481 712) (L 362192 0 30) (L 362193 0 31) (L 45865 508 491) (L 45866 644 156) (L 333540 648 481) (L 382856 8 2260) (L 333541 649 558) (L 333542 650 793));
   (Path (L 17093 483 890) (L 46057 486 19) (L 46058 486 20) (L 46059 487 147) (L 44714 485 407) (L 44715 487 102) (L 44716 487 103) (L 44717 492 382) (L 44718 501 120) (L 362194 0 32) (L 362195 0 33) (L 46062 508 492) (L 46063 644 157) (L 333491 648 482) (L 382843 8 2247) (L 333492 649 559) (L 333493 650 794));
   (Path (L 32599 296 64) (L 48201 296 859) (L 48202 296 860) (L 48204 301 110) (L 44770 296 818) (L 44771 301 88) (L 44774 301 89) (L 44775 304 273) (L 44776 307 199) (L 362216 0 54) (L 362217 0 55) (L 48207 508 503) (L 48208 644 168) (L 332182 648 493) (L 382298 8 1702) (L 332183 649 570) (L 332184 650 805));
   (Path (L 32688 320 19) (L 48398 323 903) (L 48399 323 904) (L 48400 328 42) (L 44777 323 862) (L 44778 327 179) (L 44779 328 0) (L 44780 332 124) (L 44781 338 152) (L 362218 0 56) (L 362219 0 57) (L 48403 508 504) (L 48404 644 169) (L 332097 648 494) (L 382275 8 1679) (L 332098 649 571) (L 332099 650 806));
   (Path (L 16304 395 28) (L 48595 402 348) (L 48596 402 349) (L 48597 405 114) (L 44782 402 263) (L 44783 405 29) (L 44784 405 30) (L 44785 407 366) (L 44786 415 21) (L 362220 0 58) (L 362221 0 59) (L 48600 508 505) (L 48602 644 170) (L 332042 648 495) (L 382256 8 1660) (L 332043 649 572) (L 332044 650 807));
   (Path (L 16463 418 14) (L 48791 419 714) (L 48792 419 715) (L 48793 425 214) (L 44787 419 629) (L 44788 425 129) (L 44789 425 130) (L 44790 428 111) (L 44791 433 14) (L 362222 0 60) (L 362223 0 61) (L 48796 508 506) (L 48797 644 171) (L 331946 648 496) (L 382237 8 1641) (L 331947 649 573) (L 331948 650 808));
   (Path (L 16623 439 474) (L 48987 442 287) (L 48988 442 288) (L 48989 446 86) (L 44792 442 202) (L 44793 446 1) (L 44794 446 2) (L 44795 448 225) (L 44796 451 594) (L 362224 0 62) (L 362225 0 63) (L 48992 508 507) (L 48993 644 172) (L 331895 648 497) (L 382224 8 1628) (L 331896 649 574) (L 331898 650 809));
   (Path (L 16780 454 354) (L 49179 456 352) (L 49180 456 353) (L 49181 458 86) (L 44797 456 267) (L 44798 458 1) (L 44799 458 2) (L 44800 461 206) (L 44801 465 24) (L 362226 0 64) (L 362227 0 65) (L 49184 508 508) (L 49185 644 173) (L 331841 648 498) (L 382211 8 1615) (L 331842 649 575) (L 331843 650 810));
   (Path (L 16937 470 689) (L 49373 473 166) (L 49374 473 167) (L 49375 475 84) (L 44802 473 81) (L 44803 474 885) (L 44805 475 0) (L 44806 477 123) (L 44807 481 713) (L 362228 0 66) (L 362229 0 67) (L 49378 508 509) (L 49379 644 174) (L 331759 648 499) (L 382189 8 1593) (L 331761 649 576) (L 331762 650 811));
   (Path (L 17093 483 890) (L 49566 486 62) (L 49567 486 63) (L 49568 487 189) (L 44808 485 408) (L 44809 487 104) (L 44810 487 105) (L 44811 492 383) (L 44812 501 121) (L 362230 0 68) (L 362231 0 69) (L 49571 508 510) (L 49572 644 175) (L 331704 648 500) (L 382172 8 1576) (L 331705 649 577) (L 331706 650 812));
   (Path (L 32599 296 64) (L 51702 296 900) (L 51703 296 901) (L 51704 301 129) (L 44864 296 819) (L 44865 301 90) (L 44867 301 91) (L 44868 304 274) (L 44869 307 200) (L 362252 0 90) (L 362253 0 91) (L 51707 508 521) (L 51708 644 186) (L 330910 648 511) (L 381888 8 1292) (L 330911 649 588) (L 330912 650 823));
   (Path (L 32688 320 19) (L 51895 324 35) (L 51896 324 36) (L 51897 328 82) (L 44870 323 863) (L 44871 328 1) (L 44872 328 2) (L 44873 332 125) (L 44874 338 153) (L 362254 0 92) (L 362255 0 93) (L 51900 508 522) (L 51901 644 187) (L 330862 648 512) (L 381874 8 1278) (L 330863 649 589) (L 330864 650 824))].
Definition lane (b:bool) u:=nth (if b then (8+u)%nat else u) paths    (Path (L 16304 395 28) (L 45081 402 305) (L 45082 402 306) (L 45083 405 72) (L 44688 402 262) (L 44689 405 27) (L 44690 405 28) (L 44691 407 365) (L 44692 415 20) (L 362184 0 22) (L 362185 0 23) (L 45086 508 487) (L 45087 644 152) (L 333942 648 477) (L 383066 9 202) (L 333943 649 554) (L 333944 650 789)).
Definition offset7 (b:bool):=if b then 144 else 151.
Definition vbit (b:bool):=if b then 124 else 125.
Definition part st p o w:=pick st w (t (arg p) 165 o).
Definition tag st b u:=part st (lane b u) (offset7 b) 7.
Definition skip st b u:=(part st (lane b u) (vbit b) 1=?0)||(tag st b u=?0).
Definition source st b u:=if skip st b u then 0 else if flag st (id (byp (lane b u))) then word st (id (src (lane b u))) else PrfBank.read st (tag st b u).
Definition pin p o w:=tap_expr w (t (arg p) 165 o).
Definition inv p b:=VExprUniOp VUniNeg (RV.resize 8 (join 8 7 (RV.lit 1 0) (pin p (offset7 b) 7))).
Definition wired b p:=
 atwidth (arg p) 165 /\
 drives (unused p) 1 (VExprUniOp VUniNot (pin p (vbit b) 1)) /\
 drives (zero p) 1 (VExprUniOp VUniNot (pin p (offset7 b) 7)) /\
 drives (blank p) 1 (VExprBinOp VBinLOr (op (unused p)) (op (zero p))) /\
 drives (index8 p) 8 (inv p b) /\
 drives (legal p) 1 (PrfPort.legal_index (id (index8 p))) /\
 drives (shift p) 32 (PrfBank.shift (id(index8 p))) /\
 drives (mid p) 32 (VExprCond (op (legal p)) (op (shift p)) (op (fill1 p))) /\
 drives (bank p) 32 (VExprCond (PrfPort.high (id(index8 p))) (op (mid p)) (op(fill2 p))) /\
 atwidth (byp p) 1 /\
 atwidth (src p) 32 /\
 drives (res p) 32 (VExprCond (op (byp p)) (op(src p)) (op(bank p))) /\
 drives (masked p) 32 (VExprCond (op(blank p)) (op(junk p)) (op(res p))) /\
 drives (outp p) 32 (VExprCond (op(blank p)) (RV.lit 32 0) (op(masked p))).
Local Definition port r := Result.P (id r) (ReadZero.page r) (idx r).
Local Definition atw_b f r := ResultCheck.atw_b f (port r).
Local Definition drives_b f r := ResultCheck.drives_b f (port r).
Definition check f b p:=
 atw_b f (arg p) 165 &&
 drives_b f (unused p) 1 (VExprUniOp VUniNot (pin p (vbit b) 1)) &&
 drives_b f (zero p) 1 (VExprUniOp VUniNot (pin p (offset7 b) 7)) &&
 drives_b f (blank p) 1 (VExprBinOp VBinLOr (op (unused p)) (op (zero p))) &&
 drives_b f (index8 p) 8 (inv p b) &&

 drives_b f (shift p) 32 (PrfBank.shift (id(index8 p))) &&
 drives_b f (mid p) 32 (VExprCond (op (legal p)) (op (shift p)) (op (fill1 p))) &&
 drives_b f (bank p) 32 (VExprCond (PrfPort.high (id(index8 p))) (op (mid p)) (op(fill2 p))) &&
 atw_b f (byp p) 1 &&
 atw_b f (src p) 32 &&
 drives_b f (res p) 32 (VExprCond (op (byp p)) (op(src p)) (op(bank p))) &&
 drives_b f (masked p) 32 (VExprCond (op(blank p)) (op(junk p)) (op(res p))) &&
 drives_b f (outp p) 32 (VExprCond (op(blank p)) (RV.lit 32 0) (op(masked p))).
Definition pages:=[296;301;304;307;320;323;324;327;328;332;338;395;402;405;407;415;418;419;425;428;433;439;442;445;446;448;451;454;456;457;458;461;465;470;473;474;475;477;481;483;485;486;487;492;501;508;644;648;649;650]%nat.
Definition bitmap:=Eval vm_compute in map (fun i=>existsb (Nat.eqb i) pages) (seq 0 651).
Lemma checked : let f:=ResultCheck.cache bitmap in forallb (fun u=>check f false (lane false u) && check f true (lane true u)) (seq 0 8)=true.
Proof. vm_compute;reflexivity. Qed.

Local Definition inputs_at : ResultCheck.lookup_fn :=
 let table := ResultCheck.decode (List.repeat true 10) inputs in
 fun p i => match nth_error table p with Some (Some es) => nth_error es i | _=> row_at inputs p i end.
Local Lemma inputs_ok p i: inputs_at p i = row_at inputs p i.
Proof.
 unfold inputs_at. destruct (nth_error (ResultCheck.decode _ _) p) as [[es|]|] eqn:E;try reflexivity.
 destruct (ResultCheck.agrees _ _ _ _ E) as (s & A & B). unfold row_at. now rewrite A,B.
Qed.
Local Definition filler (f:ResultCheck.lookup_fn) l := match f (ReadZero.page l) (idx l) with
 | Some (RV.Eqn k _ _ None _) => k=id l | _ => False end.
Local Lemma filler_ok l : filler inputs_at l -> PrfPort.filler l.
Proof. unfold filler. rewrite inputs_ok. exact (fun X=>X). Qed.
Local Definition special_row f b u := let p:=lane b u in
 drives (legal p) 1 (PrfPort.legal_index (id (index8 p))) /\
 filler f (fill1 p) /\ filler f (fill2 p) /\ filler f (junk p).
Local Lemma special_rows : let f:=inputs_at in fold_right (fun u Q => (special_row f false u /\ special_row f true u) /\ Q) True (seq 0 8).
Proof. vm_compute. repeat split. Qed.
Lemma special b u : (u<8)%nat -> let p:=lane b u in
 drives (legal p) 1 (PrfPort.legal_index (id (index8 p))) /\
 PrfPort.filler (fill1 p) /\ PrfPort.filler (fill2 p) /\ PrfPort.filler (junk p).
Proof.
 intro U. assert (R:In u (seq 0 8)) by (apply in_seq;lia). pose proof special_rows as S0. cbv zeta in S0. revert S0 R. generalize (seq 0 8). induction l as [|a l IH];intros X0 I0;[contradiction|]. destruct I0 as [<-|I];[destruct X0 as [[X Y] _]|exact (IH (proj2 X0) I)].
 destruct b;[clear X;rename Y into X|clear Y];destruct X as [A [B [C D]]];exact (conj A (conj (filler_ok _ B) (conj (filler_ok _ C) (filler_ok _ D)))).
Qed.
Local Lemma sound ps b p :
 check (ResultCheck.cache ps) b p=true ->
 drives (legal p) 1 (PrfPort.legal_index (id (index8 p))) -> wired b p.
Proof.
 unfold check. rewrite !andb_true_iff. intros H E.
 repeat match goal with H:_ /\ _ |- _ => destruct H end.
 unfold wired. repeat apply conj.
 all: match goal with
 | H: atw_b _ ?r ?w=true |- atwidth ?r ?w => exact (ResultCheck.atw_ok _ _ _ H)
 | H: drives_b _ ?r ?w ?e=true |- drives ?r ?w ?e => exact (ResultCheck.drives_ok _ _ _ _ H)
 | _=>exact E
 end.
Qed.
Lemma circuit b u : (u<8)%nat -> wired b (lane b u).
Proof.
 intro U. pose proof checked as T. cbv zeta in T.
 rewrite forallb_forall in T. specialize (T u ltac:(apply in_seq;lia)).
 apply andb_true_iff in T. apply (sound bitmap);[destruct b;tauto|exact (proj1 (special b u U))].
Qed.
End NpcDeepLdIqPrf.
