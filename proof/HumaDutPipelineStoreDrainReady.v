From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard
  HumaDutFrame HumaDutStore HumaDutBus HumaDutReadZero HumaDutPc HumaDutLoadCore HumaDutCsrIrq
  HumaDutStqWrite HumaDutMatchTree HumaDutMatchExtract HumaDutReadRoute HumaDutSqNextWb
  HumaDutPipelineStoreEligible HumaDutNpcDeepJalIbMux HumaDutWbRobReflect HumaDutWbRobMask.
From coqutil.Z Require Import BitOps.
Import ListNotations Frame NativeStore Bus ReadZero LoadLogic MatchTree MatchExtract.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

Module PipelineStoreDrainReady.
(* Two store-queue indices for each of the four write-buffer entries. *)
Definition index lane := nth lane [245515;245516;245528;245529;245541;245542;245554;245555] 0.
Definition select lane := nth lane [155633;155635;155638;155641;155644;155646;155650;155652] 0.
Record gate := Gate { ready:link; elig:link; extra:link }.
Definition pins := [
  Gate (L 117930 452 609) (L 117928 439 427) (L 117929 451 571);
  Gate (L 118107 452 608) (L 118104 439 425) (L 118105 451 570);
  Gate (L 118288 452 607) (L 118286 439 423) (L 118287 451 569);
  Gate (L 118466 452 606) (L 118464 439 421) (L 118465 451 568);
  Gate (L 118641 452 605) (L 118639 439 419) (L 118640 451 567);
  Gate (L 118825 452 604) (L 118822 439 417) (L 118823 451 566);
  Gate (L 119000 452 603) (L 118998 439 415) (L 118999 451 565);
  Gate (L 119180 452 602) (L 119177 439 413) (L 119178 451 564);
  Gate (L 119359 452 601) (L 119357 439 411) (L 119358 451 563);
  Gate (L 119538 452 600) (L 119535 439 409) (L 119536 451 562);
  Gate (L 119717 452 599) (L 119715 439 407) (L 119716 451 561);
  Gate (L 119895 452 598) (L 119893 439 405) (L 119894 451 560);
  Gate (L 120076 452 597) (L 120074 439 403) (L 120075 451 559);
  Gate (L 120255 452 596) (L 120252 439 401) (L 120253 451 558);
  Gate (L 120431 452 595) (L 120429 439 399) (L 120430 451 557);
  Gate (L 120612 452 594) (L 120609 439 397) (L 120610 451 556);
  Gate (L 120787 452 593) (L 120785 439 395) (L 120786 451 555);
  Gate (L 120967 452 592) (L 120964 439 393) (L 120965 451 554);
  Gate (L 121148 452 591) (L 121146 439 391) (L 121147 451 553);
  Gate (L 121324 452 590) (L 121321 439 389) (L 121322 451 552);
  Gate (L 121503 452 589) (L 121501 439 387) (L 121502 451 551);
  Gate (L 121681 452 588) (L 121679 439 385) (L 121680 451 550);
  Gate (L 121860 452 587) (L 121858 439 383) (L 121859 451 549);
  Gate (L 122040 452 586) (L 122037 439 381) (L 122038 451 548);
  Gate (L 122216 452 585) (L 122214 439 379) (L 122215 451 547);
  Gate (L 122398 452 584) (L 122395 439 377) (L 122396 451 546);
  Gate (L 122576 452 583) (L 122574 439 375) (L 122575 451 545);
  Gate (L 122751 452 582) (L 122748 439 373) (L 122749 451 544);
  Gate (L 122932 452 581) (L 122930 439 371) (L 122931 451 543);
  Gate (L 123109 452 580) (L 123107 439 369) (L 123108 451 542);
  Gate (L 123288 452 579) (L 123286 439 367) (L 123287 451 541);
  Gate (L 123468 452 578) (L 123466 439 365) (L 123467 451 540);
  Gate (L 123645 452 577) (L 123643 439 363) (L 123644 451 539);
  Gate (L 123825 452 576) (L 123822 439 361) (L 123823 451 538);
  Gate (L 124002 452 575) (L 124000 439 359) (L 124001 451 537);
  Gate (L 124182 452 574) (L 124179 439 357) (L 124180 451 536);
  Gate (L 124361 452 573) (L 124359 439 355) (L 124360 451 535);
  Gate (L 124538 452 572) (L 124535 439 353) (L 124536 451 534);
  Gate (L 124718 452 571) (L 124716 439 351) (L 124717 451 533);
  Gate (L 124894 452 570) (L 124892 439 349) (L 124893 451 532);
  Gate (L 125072 452 569) (L 125070 439 347) (L 125071 451 531);
  Gate (L 125252 452 568) (L 125249 439 345) (L 125250 451 530);
  Gate (L 125437 452 567) (L 125435 439 343) (L 125436 451 529);
  Gate (L 125618 452 566) (L 125615 439 341) (L 125616 451 528);
  Gate (L 125793 452 565) (L 125791 439 339) (L 125792 451 527);
  Gate (L 125974 452 564) (L 125972 439 337) (L 125973 451 526);
  Gate (L 126150 452 563) (L 126148 439 335) (L 126149 451 525);
  Gate (L 126325 452 562) (L 126322 439 333) (L 126323 451 524);
  Gate (L 126505 452 561) (L 126503 439 331) (L 126504 451 523);
  Gate (L 126682 452 560) (L 126679 439 329) (L 126680 451 522);
  Gate (L 126857 452 559) (L 126855 439 327) (L 126856 451 521);
  Gate (L 127035 452 558) (L 127032 439 325) (L 127033 451 520);
  Gate (L 127211 452 557) (L 127209 439 323) (L 127210 451 519);
  Gate (L 127394 452 556) (L 127391 439 321) (L 127392 451 518);
  Gate (L 127568 452 555) (L 127566 439 319) (L 127567 451 517);
  Gate (L 127745 452 554) (L 127742 439 317) (L 127743 451 516);
  Gate (L 127902 452 553) (L 127900 439 315) (L 127901 451 515);
  Gate (L 128058 452 552) (L 128056 439 313) (L 128057 451 514);
  Gate (L 128214 452 551) (L 128212 439 311) (L 128213 451 513);
  Gate (L 128371 452 550) (L 128369 439 309) (L 128370 451 512);
  Gate (L 128528 452 614) (L 128526 439 435) (L 128527 451 576);
  Gate (L 128689 452 612) (L 128687 439 433) (L 128688 451 574);
  Gate (L 128860 452 611) (L 128858 439 431) (L 128859 451 573);
  Gate (L 129038 452 610) (L 129035 439 429) (L 129036 451 572)].
Definition z := L 0 0 0.
Definition row i := nth i pins (Gate z z z).
Definition leaf i := let r:=ready (row i) in
  Field 1 (Tap (id r) 1 None (ReadZero.page r) (idx r)).
Definition vector :=
(Cat (Cat (Cat (Cat (Cat (Cat (leaf 63) (leaf 62)) (Cat (leaf 61) (leaf 60))) (Cat (Cat (leaf 59) (leaf 58)) (Cat (leaf 57) (leaf 56)))) (Cat (Cat (Cat (leaf 55) (leaf 54)) (Cat (leaf 53) (leaf 52))) (Cat (Cat (leaf 51) (leaf 50)) (Cat (leaf 49) (leaf 48))))) (Cat (Cat (Cat (Cat (leaf 47) (leaf 46)) (Cat (leaf 45) (leaf 44))) (Cat (Cat (leaf 43) (leaf 42)) (Cat (leaf 41) (leaf 40)))) (Cat (Cat (Cat (leaf 39) (leaf 38)) (Cat (leaf 37) (leaf 36))) (Cat (Cat (leaf 35) (leaf 34)) (Cat (leaf 33) (leaf 32)))))) (Cat (Cat (Cat (Cat (Cat (leaf 31) (leaf 30)) (Cat (leaf 29) (leaf 28))) (Cat (Cat (leaf 27) (leaf 26)) (Cat (leaf 25) (leaf 24)))) (Cat (Cat (Cat (leaf 23) (leaf 22)) (Cat (leaf 21) (leaf 20))) (Cat (Cat (leaf 19) (leaf 18)) (Cat (leaf 17) (leaf 16))))) (Cat (Cat (Cat (Cat (leaf 15) (leaf 14)) (Cat (leaf 13) (leaf 12))) (Cat (Cat (leaf 11) (leaf 10)) (Cat (leaf 9) (leaf 8)))) (Cat (Cat (Cat (leaf 7) (leaf 6)) (Cat (leaf 5) (leaf 4))) (Cat (Cat (leaf 3) (leaf 2)) (Cat (leaf 1) (leaf 0))))))).
Definition ps := [439;451;452]%nat.
Definition check f r :=
  WbRobReflect.drives_b f (ready r) 1 (VExprBinOp VBinLAnd (op (elig r)) (op (extra r))) &&
  WbRobReflect.shape_b f (elig r) 1 && WbRobReflect.shape_b f (extra r) 1.
Lemma gates : (let f:=WbRobMask.cache ps in forallb (check f) pins)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma tree_ok : well vector.
Proof. apply (checked [452%nat]). vm_compute;reflexivity. Qed.
Lemma width : width_of_tree vector=64.
Proof. vm_compute;reflexivity. Qed.
Definition shift lane := VExprBinOp VBinShr (expr vector) (VExprBinOp VBinMul (node (index lane)) (RV.num 1)).
Definition valid lane :=
  located 855 (Z.to_nat (index lane-244851)) (index lane) 6 /\
  row_at cells 454 (328+lane) = Some (assignment (select lane) 1 (shift lane)).
Lemma ports lane : (lane<8)%nat -> valid lane.
Proof. intro J. do 8 (destruct lane;[vm_compute;repeat split;reflexivity|]);lia. Qed.
Lemma seek_ok :
  map (fun i=> seek vector (Z.of_nat i) 1) (seq 0 64) =
  map (fun i=> Some (id (ready (row i)),0)) (seq 0 64).
Proof. vm_compute;reflexivity. Qed.
Local Opaque vector.
Lemma at_bit i : (i<64)%nat -> seek vector (Z.of_nat i) 1=Some (id (ready (row i)),0).
Proof.
  intro I. pose proof (f_equal (fun xs=>nth_error xs i) seek_ok) as E. cbv beta in E.
  rewrite !nth_error_map,!nth_error_seq,(proj2 (Nat.ltb_lt _ _) I) in E.
  cbn [option_map Nat.add] in E. now injection E.
Qed.
Lemma low d st i : observed d st -> (i<64)%nat -> flag st (id (elig (row i)))=false ->
  word st (id (ready (row i)))=0.
Proof.
  intros H I F. pose proof (proj1 (forallb_forall _ _) gates _ (@nth_In _ i pins (Gate z z z)
    ltac:(change (i<64)%nat;exact I))) as C.
  change (check (WbRobMask.cache ps) (row i)=true) in C.
  unfold check in C. rewrite !andb_true_iff in C. destruct C as [[T A] B].
  pose proof (NpcDeepJalIbMux.eqn _ _ _ _ T) as D.
  pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ D
     (tap_bit _ _ H _ _ _ (NpcDeepJalIbMux.dimension _ _ _ A))
     (tap_bit _ _ H _ _ _ (NpcDeepJalIbMux.dimension _ _ _ B))) as M.
  rewrite F in M. unfold word. rewrite (proj2 (PhysicalGuard.field _ _ _ _ M)). reflexivity.
Qed.
Lemma select_at d st lane q : observed d st -> (lane<8)%nat -> 0<=q<64 ->
  word st (index lane)=q -> flag st (id (elig (row (Z.to_nat q))))=false ->
  flag st (select lane)=false.
Proof.
  intros H J Q E F. destruct (ports _ J) as [T D].
  pose proof (low d st (Z.to_nat q) H ltac:(lia) F) as Z.
  assert (U:0<=word st (id (ready (row (Z.to_nat q))))<2^1) by lia.
  pose proof (MatchExtract.full d st vector (Z.of_nat (Z.to_nat q)) 1 _ H tree_ok
    ltac:(lia) ltac:(lia) ltac:(rewrite width;lia) (at_bit (Z.to_nat q) ltac:(lia)) U) as P.
  rewrite Z2Nat.id,Z in P by lia. unfold cut,StqWrite.cut in P. rewrite bitSlice_alt in P by lia.
  unfold bitSlice' in P. replace (q+1-q) with 1 in P by lia.
  rewrite <- Z.shiftr_div_pow2 in P by lia.
  destruct (evaluate d st _ H tree_ok) as [B A]. rewrite width in A,B.
  destruct (PhysicalPc.get _ _ H _ _ _ _ T) as [_ L]. rewrite E in L.
  apply (ReadRoute.bit_value d st). apply (compute _ _ H _ _ _ _ _ _ D).
  unfold ev,RV.resize,RV.cast,shift,node in *. cbn [evalExpr sfbits]. unfold rd in L. rewrite A,L.
  change (Sret (HMapBits (szBAnd (Build_SZ (Z.shiftr (contents st vector mod 2^64)
      (((q mod 2^6)*1) mod 2^32) mod 2^1) 1 false) (Build_SZ (2^1-1) 1 false))) = value 1 0).
  rewrite (Z.mod_small _ _ B),(Z.mod_small q (2^6) Q),Z.mul_1_r,
    (Z.mod_small q (2^32) ltac:(lia)),P. reflexivity.
Qed.

(* Each d_rdy leaf is qualified by its own d_elig, before the index mux. *)
Lemma eligibility :
  map (fun i=>id (elig (row i))) (seq 0 64) =
  map (fun i=>id (PipelineStoreEligible.eligible i)) (seq 0 64).
Proof. vm_compute;reflexivity. Qed.
Lemma same_eligible i : (i<64)%nat -> id (elig (row i))=id (PipelineStoreEligible.eligible i).
Proof.
  intro I. pose proof (f_equal (fun xs=>nth_error xs i) eligibility) as E. cbv beta in E.
  rewrite !nth_error_map,!nth_error_seq,(proj2 (Nat.ltb_lt _ _) I) in E.
  cbn [option_map Nat.add] in E. now injection E.
Qed.
Theorem zero d st lane q :
  observed d st -> (lane<8)%nat -> 0<=q<64 -> SqNextWb.committed st q=false ->
  Bus.word st (index lane)=q -> LoadLogic.flag st (select lane)=false.
Proof.
  intros H J Q C X. apply (select_at _ _ _ _ H J Q X). rewrite same_eligible by lia.
  apply (PipelineStoreEligible.blocked d st (Z.to_nat q) H ltac:(lia)).
  now rewrite Z2Nat.id by lia.
Qed.
End PipelineStoreDrainReady.
