From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutStore HumaDutBus.
Import ListNotations NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutRobDoneTally HumaDutRobDoneEnqueue.

Module PipelineRpPins.
Definition kept i:=nth i [(L 157468 512 105);(L 157474 521 646);(L 157490 528 136);(L 157506 539 861)] (L 0 0 0).
Definition space i:=nth i [(L 157507 514 212);(L 157509 523 500);(L 157511 532 935);(L 157524 543 52)] (L 0 0 0).
Definition sums i:=nth i [(L 157508 518 146);(L 157510 524 544);(L 157512 535 477)] (L 0 0 0).
Definition pick_ok i:=nth i [(L 157145 325 180);(L 157226 357 313);(L 157307 384 230);(L 157388 417 46)] (L 0 0 0).
Definition pick_ix i:=nth i [(L 157515 505 481);(L 157518 526 279);(L 157522 571 1141);(L 157527 624 305)] (L 0 0 0).
Definition resident_id i:=nth i [(L 247230 856 720)] (L 0 0 0).
Definition pos i:=nth i [(L 247225 856 715);(L 247226 856 716);(L 247227 856 717);(L 247228 856 718)] (L 0 0 0).
Definition latch i:=nth i [(L 331943 520 228);(L 331942 641 691);(L 331941 641 689);(L 331940 641 687)] (L 0 0 0).
Definition freezer i:=nth i [(L 157465 510 1156);(L 157471 520 227);(L 157487 526 269);(L 157502 538 290)] (L 0 0 0).
Definition alive i:=nth i [(L 157467 296 536);(L 157473 296 537);(L 157489 296 538);(L 157504 296 539)] (L 0 0 0).
Definition keep_slot i:=nth i [(L 157464 508 465);(L 157470 518 144);(L 157485 524 539);(L 157501 535 472)] (L 0 0 0).
Definition consumed i:=nth i [(L 95851 505 466);(L 95855 514 211);(L 95859 523 499);(L 95863 532 934)] (L 0 0 0).
Definition empty i:=nth i [(L 157466 295 214);(L 157472 295 215);(L 157488 295 216);(L 157503 295 217)] (L 0 0 0).
Definition index_mux i j:=nth j (nth i [[(L 157515 505 481)];
[(L 331994 521 647);(L 331991 530 65);(L 331987 573 466);(L 331984 640 232)];
[(L 331980 528 138);(L 331977 532 937);(L 331973 573 465);(L 331970 640 231)];
[(L 331966 539 863);(L 331963 543 54);(L 331960 573 464);(L 331957 640 230)]] []) (L 0 0 0).
Definition take_mux i j:=nth j (nth i [[(L 157469 518 145)];
[(L 331996 526 270);(L 331993 528 137);(L 331989 532 936);(L 331986 535 478)];
[(L 331982 538 291);(L 331979 539 862);(L 331976 543 53);(L 331972 563 28)];
[(L 331969 567 127);(L 331965 569 368);(L 331962 571 1136);(L 331959 573 460)]] []) (L 0 0 0).
Definition matches i j:=nth j (nth i [[];
[(L 157476 520 231);(L 157478 520 232);(L 157481 520 233);(L 157483 520 234)];
[(L 157491 526 271);(L 157494 526 272);(L 157496 526 273);(L 157498 526 274)];
[(L 157513 538 292);(L 157516 538 293);(L 157520 538 294);(L 157523 538 295)]] []) (L 0 0 0).
Definition grants i j:=nth j (nth i [[(L 157469 518 145)];
[(L 157477 524 540);(L 157480 524 541);(L 157482 524 542);(L 157484 524 543)];
[(L 157493 535 473);(L 157495 535 474);(L 157497 535 475);(L 157500 535 476)];
[(L 157514 563 24);(L 157517 563 25);(L 157521 563 26);(L 157526 563 27)]] []) (L 0 0 0).
Definition taken i:=nth i [(L 157469 518 145);(L 331986 535 478);(L 331972 563 28);(L 331959 573 460)] (L 0 0 0).
Definition next_addr i:=nth i [(L 157515 505 481);(L 331984 640 232);(L 331970 640 231);(L 331957 640 230)] (L 0 0 0).

Definition count i:=match i with O=>RV.lit 3 0|S n=>op (sums n) end.
Definition unit i:=join 3 1 (RV.lit 2 0) (op (space i)).
Definition prefix i:=VExprBinOp VBinAdd (count i) (unit i).
Definition match_expr i j:=match j with O=>not5 (count i)|S _=>VExprBinOp VBinEq (count i) (RV.lit 3 (Z.of_nat j)) end.
Definition check i:=atwidth (kept i) 1 /\ drives (space i) 1 (not5 (op (kept i))) /\
 ((i<3)%nat -> drives (sums i) 3 (prefix i)).
Definition pv j:=t (pick_ok j) 64 63.
Definition test i j:=proper 1 (pv j) /\ atwidth (pick_ix j) 6 /\
 drives (grants i j) 1 (la (op (space i)) (tap_expr 1 (pv j))) /\
 ((0<i)%nat -> drives (matches i j) 1 (match_expr i j)).
Definition keep st i:=flag st (id (kept i)).
Definition available st i:=negb (keep st i).
Definition slot st i j:=available st i=true /\ RobTally.tally (available st) i=Z.of_nat j.
Definition accept st j:=Z.testbit (word st (nth j [157145;157226;157307;157388] 0)) 63=true.
Definition addr st j:=word st (nth j [157515;157518;157522;157527] 0).
Lemma good i:(i<4)%nat -> check i.
Proof. intro I;do 4 (destruct i;[vm_compute;repeat constructor;intros;try discriminate;try lia|]);lia. Qed.
Lemma pins i j:(i<4)%nat -> (j<4)%nat -> (i=O -> j=O) -> test i j.
Proof.
 intros I J E. destruct i as [|[|[|[|i]]]];[rewrite (E eq_refl)| | | |lia];
 try (destruct j as [|[|[|[|j]]]];try lia);vm_compute;repeat constructor;intros;try discriminate;try lia.
Qed.
Lemma unique st i l j: slot st i j -> slot st l j -> i=l.
Proof.
 intros [I Q] [L T]. destruct (Nat.lt_trichotomy i l) as [D|[D|D]];[|assumption|].
 - pose proof (RobEnqueue.ordered (available st) i l D I);lia.
 - pose proof (RobEnqueue.ordered (available st) l i D L);lia.
Qed.
End PipelineRpPins.
