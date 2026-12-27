From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import Bus LoadLogic ReadZero.

From Huma Require Import HumaDutWbRobMask HumaDutReadRoute.

From Huma Require Import HumaDutArbKill HumaDutCsrIrq.

From Huma Require Import HumaDutArbKill.

From Huma Require Import HumaDutNpcDeepLdIqStage.
From Huma Require Import HumaDutNpcDeepLdIqOcc.

From Huma Require Import HumaDutReadZero.

From Huma Require Import HumaDutStqFastTypeQPins.
Module NpcDeepLdIqMaskPins.
Import ReadZero NpcDeepLdIqStage WbRobMask.
Definition drives_b (f:lookup_fn) l w e :=
 match f (ReadZero.page l) (idx l) with
 | Some (RV.Eqn j u false None x) => (j =? id l) && (u =? w) && StqFastTypeQPins.same x (RV.resize w e)
 | _=>false end.
Lemma drives_ok ps l w e : drives_b (cache ps) l w e=true -> drives l w e.
Proof.
 unfold drives_b,drives. rewrite cache_ok.
 destruct (row_at cells _ _) as [[j u [] [a|] y]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] X]. now rewrite (StqFastTypeQPins.sound _ _ X).
Qed.
Record chain:=R {land32:link; conflict:link; killed:link}.
Definition rows:=[
R (L 22962 765 475) (L 22963 766 281) (L 22964 767 616);
R (L 23023 765 477) (L 23024 766 283) (L 23026 767 617);
R (L 23085 765 479) (L 23086 766 285) (L 23087 767 618);
R (L 23145 765 481) (L 23146 766 287) (L 23148 767 619);
R (L 23206 765 483) (L 23207 766 289) (L 23208 767 620);
R (L 23267 765 485) (L 23268 766 291) (L 23270 767 621);
R (L 23329 765 487) (L 23330 766 293) (L 23331 767 622);
R (L 23389 765 489) (L 23390 766 295) (L 23392 767 623);
R (L 23450 765 491) (L 23451 766 297) (L 23452 767 624);
R (L 23511 765 493) (L 23512 766 299) (L 23514 767 625);
R (L 23573 765 495) (L 23574 766 301) (L 23575 767 626);
R (L 23633 765 497) (L 23634 766 303) (L 23636 767 627);
R (L 23694 765 499) (L 23695 766 305) (L 23696 767 628);
R (L 23755 765 501) (L 23756 766 307) (L 23758 767 629);
R (L 23817 765 503) (L 23818 766 309) (L 23819 767 630);
R (L 23877 765 505) (L 23878 766 311) (L 23880 767 631);
R (L 23938 765 507) (L 23939 766 313) (L 23940 767 632);
R (L 23999 765 509) (L 24000 766 315) (L 24002 767 633);
R (L 24063 765 511) (L 24064 766 317) (L 24065 767 634);
R (L 24125 765 513) (L 24126 766 319) (L 24127 767 635);
R (L 24188 765 515) (L 24189 766 321) (L 24190 767 636);
R (L 24251 765 517) (L 24252 766 323) (L 24254 767 637);
R (L 24314 765 519) (L 24315 766 325) (L 24316 767 638);
R (L 24376 765 521) (L 24377 766 327) (L 24378 767 639);
R (L 24439 765 523) (L 24440 766 329) (L 24441 767 640);
R (L 24499 765 525) (L 24500 766 331) (L 24502 767 641);
R (L 24560 765 527) (L 24561 766 333) (L 24562 767 642);
R (L 24620 765 529) (L 24621 766 335) (L 24623 767 643);
R (L 24682 765 531) (L 24683 766 337) (L 24684 767 644);
R (L 24743 765 533) (L 24744 766 339) (L 24746 767 645);
R (L 24805 765 535) (L 24806 766 341) (L 24807 767 646);
R (L 24865 765 537) (L 24866 766 343) (L 24868 767 647);
R (L 24926 765 539) (L 24927 766 345) (L 24928 767 648);
R (L 24987 765 541) (L 24988 766 347) (L 24990 767 649);
R (L 25050 765 543) (L 25051 766 349) (L 25052 767 650);
R (L 25110 765 545) (L 25111 766 351) (L 25113 767 651);
R (L 25171 765 547) (L 25172 766 353) (L 25173 767 652);
R (L 25232 765 549) (L 25233 766 355) (L 25235 767 653);
R (L 25294 765 551) (L 25295 766 357) (L 25296 767 654);
R (L 25354 765 553) (L 25355 766 359) (L 25357 767 655);
R (L 25416 765 555) (L 25417 766 361) (L 25418 767 656);
R (L 25477 765 557) (L 25478 766 363) (L 25480 767 657);
R (L 25538 765 559) (L 25539 766 365) (L 25540 767 658);
R (L 25600 765 561) (L 25601 766 367) (L 25603 767 659);
R (L 25664 765 563) (L 25665 766 369) (L 25666 767 660);
R (L 25727 765 565) (L 25728 766 371) (L 25729 767 661);
R (L 25789 765 567) (L 25790 766 373) (L 25791 767 662);
R (L 25851 765 569) (L 25852 766 375) (L 25854 767 663);
R (L 25915 765 571) (L 25916 766 377) (L 25917 767 664);
R (L 25978 765 573) (L 25979 766 379) (L 25980 767 665);
R (L 26039 765 575) (L 26040 766 381) (L 26041 767 666);
R (L 26099 765 577) (L 26100 766 383) (L 26102 767 667);
R (L 26161 765 579) (L 26162 766 385) (L 26163 767 668);
R (L 26222 765 581) (L 26223 766 387) (L 26225 767 669);
R (L 26283 765 583) (L 26284 766 389) (L 26285 767 670);
R (L 26343 765 585) (L 26344 766 391) (L 26346 767 671);
R (L 26404 765 587) (L 26405 766 393) (L 26406 767 672);
R (L 26464 765 589) (L 26465 766 395) (L 26467 767 673);
R (L 26525 765 591) (L 26526 766 397) (L 26527 767 674);
R (L 26585 765 593) (L 26586 766 399) (L 26589 767 675);
R (L 26648 765 595) (L 26649 766 401) (L 26650 767 676);
R (L 26709 765 597) (L 26710 766 403) (L 26712 767 677);
R (L 26770 765 599) (L 26771 766 405) (L 26772 767 678);
R (L 26830 765 601) (L 26831 766 407) (L 26833 767 679)].
Definition ps:=[765;766;767;768]%nat.
Definition z:=L 0 0 0.
Definition at_row i:=nth i rows (R z z z).
Definition deps i:=let x:=NpcDeepLdIqStage.source (cell i) in Tap (id x) 165 (Some 38) (ReadZero.page x) (idx x).
Definition accept i:=NpcDeepLdIqOcc.allow (NpcDeepLdIqOcc.state i).
Definition check f i:=
 let p:=at_row i in
 drives_b f (land32 p) 32 (VExprBinOp VBinBAnd (tap_expr 32 (deps i)) (node 165934)) &&
 drives_b f (conflict p) 1 (VExprUniOp VUniOr (op (land32 p))) &&
 drives_b f (killed p) 1 (la (node 7241) (op (conflict p))) &&
 drives_b f (accept i) 1 (VExprUniOp VUniNot (op (killed p))).
Lemma cert : let f:=cache ps in forallb (check f) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma detected d st i : observed d st -> (i<64)%nat ->
 flag st (id (accept i))=true -> flag st 89879=false -> flag st 236994=true ->
 Z.land (pick st 32 (deps i)) (word st 165934)=0.
Proof.
 intros H I Y F K.
 pose proof (proj1 (forallb_forall _ _) cert _ (proj2 (in_seq 64 0 i) ltac:(lia))) as T.
 unfold check in T. cbv zeta in T. rewrite !andb_true_iff in T.
 destruct T as [[[A B] C] D].
 assert (P:proper 32 (deps i)).
 { split;[exact (width_of _ _ _ (proj1 (proj2 (proj2 (NpcDeepLdIqStage.verified _ I)))))|].
   change (0<=38 /\ 38+32<=165 /\ 165<2^32);lia. }
 pose proof (ArbKill.conflict _ _ H _ _ _ P (drives_ok _ _ _ _ A)
   (drives_ok _ _ _ _ B)) as W.
 pose proof (ArbKill.invert _ _ H 175015 288 208 89879 _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto))) as N.
 pose proof (CsrIrq.land _ _ H 7241 295 220 236994 175015 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto)) N) as M.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ (drives_ok _ _ _ _ C) M W) as G.
 pose proof (ArbKill.invert _ _ H _ _ _ _ _ (drives_ok _ _ _ _ D) G) as L0.
 rewrite (ReadRoute.bit_value _ _ _ _ L0),F,K,!andb_true_l,negb_involutive,Z.eqb_eq in Y.
 exact Y.
Qed.
End NpcDeepLdIqMaskPins.
