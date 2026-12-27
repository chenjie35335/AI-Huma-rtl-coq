From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutNpcBankCheck HumaDutReadZero HumaDutLoadCore HumaDutPc
 HumaDutExLoadResponse HumaDutPipelineLoadSample HumaDutPipelineLoadRawClock HumaDutResultCheck
 HumaDutMemReadySeen HumaDutMemReadySelector HumaDutPipelineWriteInput HumaDutNpcDeepLdIqLsuDataPins
 HumaNative HumaDutEdge HumaDutTrace HumaDutPack HumaDutSelect HumaDutExLoadMux.
Module PipelineLoadPresent.
Import Bus LoadLogic NpcBankCheck ReadZero MemReadySeen.
Record pins:=R {latch:link;aux:link;idle:link;preload:link}.
Definition pin k p n:=L k (Z.to_nat p) (Z.to_nat n).
Definition nodes:=[
R (pin 323580 837 602) (pin 323546 837 227) (pin 379575 7 1229) (pin 323535 836 641);
 R (pin 318022 837 597) (pin 317989 837 221) (pin 377948 6 1890) (pin 317977 836 634);
 R (pin 312284 837 592) (pin 312250 837 215) (pin 376215 6 157) (pin 312239 836 627);
 R (pin 306726 837 587) (pin 306693 837 209) (pin 374544 5 775) (pin 306682 836 620);
 R (pin 301336 837 582) (pin 301302 837 203) (pin 372927 4 1446) (pin 301291 836 613);
 R (pin 295931 837 577) (pin 295897 837 197) (pin 371298 3 2126) (pin 295886 836 606);
 R (pin 290611 837 572) (pin 290578 837 191) (pin 371065 3 1893) (pin 290566 836 599);
 R (pin 285128 837 567) (pin 285092 837 185) (pin 369271 3 99) (pin 285081 836 592);
 R (pin 281027 837 562) (pin 281023 837 179) (pin 367539 2 666) (pin 281022 836 585);
 R (pin 277723 837 557) (pin 277688 837 173) (pin 366642 1 2038) (pin 277677 836 578);
 R (pin 272392 837 547) (pin 272361 837 161) (pin 365406 1 802) (pin 272350 836 564);
 R (pin 358299 837 542) (pin 358270 837 155) (pin 394164 13 2299) (pin 358261 836 557);
 R (pin 353877 837 537) (pin 353868 837 149) (pin 392212 13 347) (pin 353867 836 550);
 R (pin 349478 837 532) (pin 349468 837 143) (pin 390290 12 732) (pin 349459 836 543);
 R (pin 345078 837 527) (pin 345068 837 137) (pin 388359 11 1109) (pin 345067 836 536);
 R (pin 336851 837 522) (pin 336511 837 131) (pin 384140 9 1276) (pin 336406 836 529);
 R (pin 283929 837 517) (pin 283718 837 125) (pin 368467 2 1594) (pin 283618 836 522);
 R (pin 335293 837 512) (pin 335289 837 119) (pin 383574 9 710) (pin 335288 836 515);
 R (pin 334837 837 507) (pin 334832 837 113) (pin 383384 9 520) (pin 334831 836 508);
 R (pin 333927 837 502) (pin 333924 837 107) (pin 383062 9 198) (pin 333923 836 501);
 R (pin 333580 837 492) (pin 333577 837 95) (pin 382865 9 1) (pin 333576 836 487);
 R (pin 333538 837 487) (pin 333535 837 89) (pin 382854 8 2258) (pin 333534 836 480);
 R (pin 333498 837 482) (pin 333495 837 83) (pin 382844 8 2248) (pin 333494 836 473);
 R (pin 333456 837 477) (pin 333453 837 77) (pin 382833 8 2237) (pin 333452 836 466);
 R (pin 332987 837 472) (pin 332984 837 71) (pin 382638 8 2042) (pin 332983 836 459);
 R (pin 332945 837 467) (pin 332942 837 65) (pin 382627 8 2031) (pin 332941 836 452);
 R (pin 332902 837 462) (pin 332899 837 59) (pin 382616 8 2020) (pin 332898 836 445);
 R (pin 332863 837 457) (pin 332860 837 53) (pin 382606 8 2010) (pin 332859 836 438);
 R (pin 332795 837 452) (pin 332792 837 47) (pin 382595 8 1999) (pin 332791 836 431);
 R (pin 332559 837 447) (pin 332556 837 41) (pin 382454 8 1858) (pin 332555 836 424);
 R (pin 332337 837 437) (pin 332333 837 29) (pin 382325 8 1729) (pin 332332 836 410);
 R (pin 332190 837 432) (pin 332186 837 23) (pin 382299 8 1703) (pin 332185 836 403);
 R (pin 332142 837 427) (pin 332139 837 17) (pin 382288 8 1692) (pin 332138 836 396);
 R (pin 332095 837 422) (pin 332091 837 11) (pin 382272 8 1676) (pin 332090 836 389);
 R (pin 332050 837 417) (pin 332047 837 5) (pin 382258 8 1662) (pin 332045 836 382);
 R (pin 332002 837 412) (pin 331998 836 847) (pin 382241 8 1645) (pin 331997 836 375);
 R (pin 331903 837 407) (pin 331900 836 841) (pin 382226 8 1630) (pin 331899 836 368);
 R (pin 331855 837 402) (pin 331852 836 835) (pin 382213 8 1617) (pin 331851 836 361);
 R (pin 331802 837 397) (pin 331799 836 829) (pin 382199 8 1603) (pin 331798 836 354);
 R (pin 331757 837 392) (pin 331754 836 823) (pin 382186 8 1590) (pin 331751 836 347);
 R (pin 331712 837 382) (pin 331708 836 811) (pin 382173 8 1577) (pin 331707 836 333);
 R (pin 331665 837 377) (pin 331662 836 805) (pin 382160 8 1564) (pin 331661 836 326);
 R (pin 331620 837 372) (pin 331617 836 799) (pin 382147 8 1551) (pin 331616 836 319);
 R (pin 331576 837 357) (pin 331573 836 781) (pin 382133 8 1537) (pin 331572 836 298);
 R (pin 331532 837 347) (pin 331529 836 769) (pin 382121 8 1525) (pin 331528 836 284);
 R (pin 331487 837 342) (pin 331484 836 763) (pin 382107 8 1511) (pin 331483 836 277);
 R (pin 331446 837 337) (pin 331443 836 757) (pin 382096 8 1500) (pin 331442 836 270);
 R (pin 331086 837 332) (pin 331083 836 751) (pin 381946 8 1350) (pin 331082 836 263);
 R (pin 331037 837 327) (pin 331033 836 745) (pin 381931 8 1335) (pin 331032 836 256);
 R (pin 330994 837 322) (pin 330991 836 739) (pin 381918 8 1322) (pin 330990 836 249);
 R (pin 330948 837 312) (pin 330944 836 727) (pin 381904 8 1308) (pin 330943 836 235);
 R (pin 330869 837 307) (pin 330866 836 721) (pin 381875 8 1279) (pin 330865 836 228);
 R (pin 330819 837 302) (pin 330816 836 715) (pin 381862 8 1266) (pin 330815 836 221);
 R (pin 330745 837 297) (pin 330741 836 709) (pin 381845 8 1249) (pin 330740 836 214);
 R (pin 330672 837 292) (pin 330668 836 703) (pin 381827 8 1231) (pin 330667 836 207);
 R (pin 330627 837 611) (pin 330623 837 237) (pin 381815 8 1219) (pin 330622 836 648);
 R (pin 330528 837 552) (pin 330525 837 167) (pin 381802 8 1206) (pin 330524 836 571);
 R (pin 330420 837 497) (pin 330417 837 101) (pin 381780 8 1184) (pin 330416 836 494);
 R (pin 330377 837 442) (pin 330374 837 35) (pin 381770 8 1174) (pin 330373 836 417);
 R (pin 330325 837 387) (pin 330321 836 817) (pin 381758 8 1162) (pin 330320 836 340);
 R (pin 330141 837 317) (pin 330138 836 733) (pin 381748 8 1152) (pin 330137 836 242);
 R (pin 329711 837 352) (pin 329708 836 775) (pin 381481 8 885) (pin 329707 836 291);
 R (pin 329666 837 367) (pin 329663 836 793) (pin 381471 8 875) (pin 329662 836 312);
 R (pin 329623 837 362) (pin 329620 836 787) (pin 381461 8 865) (pin 329619 836 305)].
Definition row q:=nth (Z.to_nat q) nodes (R (pin 0 0 0) (pin 0 0 0) (pin 0 0 0) (pin 0 0 0)).
Definition saved q:=present (at_slot q).
Definition capture q:=take (at_slot q).
Definition clear q:=PipelineLoadRawClock.clear (PipelineLoadRawClock.row q).
Definition mask:=PipelineLoadRawClock.mask.
Definition latch_b (f:ResultCheck.lookup_fn) q :=
 match f (ReadZero.page (saved q)) (ReadZero.idx (saved q)) with
 | Some (RV.Eqn j u true None e) =>
    (j=?id (saved q)) && (u=?1) && ResultCheck.same e (RV.resize 1 (op (latch (row q))))
 | _ => false end.
Definition test_with (probe:link->bool) f n:=let q:=Z.of_nat n in let r:=row q in
 (id (capture q)=?id (PipelineLoadRawClock.enable (PipelineLoadRawClock.row q))) &&
 widthb f (clear q) 1 && widthb f (capture q) 1 && widthb f (saved q) 1 && probe (idle r) &&
 drive f (preload r) 1 (VExprCond (op (capture q)) (RV.lit 1 1) (op (saved q))) &&
 drive f (aux r) 1 (VExprCond (op (clear q)) (op (idle r)) (op (preload r))) &&
 drive f (latch r) 1 (VExprCond (op (clear q)) (RV.lit 1 0) (op (aux r))) &&
 latch_b f q.
Definition test := Eval cbv beta delta [test_with] in test_with inputb.
Local Lemma computed:let c:=ResultCheck.decode NpcDeepLdIqLsuDataPins.input_mask inputs in
 let f:=ResultCheck.cache mask in
 forallb (test_with (NpcDeepLdIqLsuDataPins.byinput c) f) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma checked:forallb (test (ResultCheck.cache mask)) (seq 0 64)=true.
Proof.
 apply forallb_forall. intros n H.
 pose proof (proj1 (forallb_forall _ _) computed n H) as X.
 unfold test_with in X. rewrite NpcDeepLdIqLsuDataPins.byinput_ok in X. exact X.
Qed.

Lemma cert q:0<=q<64 -> test (ResultCheck.cache mask) (Z.to_nat q)=true.
Proof. intro Q. exact (proj1 (forallb_forall _ _) checked (Z.to_nat q) ltac:(apply in_seq;lia)). Qed.
Lemma taking d st q:observed d st -> 0<=q<64 ->
 MemReadySelector.available st q=false -> PipelineLoadSample.taking st q=false.
Proof.
 intros _ Q V. pose proof (cert _ Q) as W. unfold test in W. rewrite Z2Nat.id in W by lia. cbv zeta in W.
 rewrite !andb_true_iff in W. destruct W as [[[[[[[[T _] _] _] _] _] _] _] _].
 apply Z.eqb_eq in T. unfold PipelineLoadSample.taking. rewrite <-T.
 apply orb_false_iff in V. exact (proj1 V).
Qed.
Lemma latch_ok m q:latch_b (ResultCheck.cache m) q=true ->
 row_at cells (ReadZero.page (saved q)) (ReadZero.idx (saved q)) =
 Some (RV.Eqn (id (saved q)) 1 true None (RV.resize 1 (op (latch (row q))))).
Proof.
 unfold latch_b. rewrite ResultCheck.cache_ok.
 destruct (row_at _ _ _) as [[j u [] [a|] y]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] X].
 now rewrite (ResultCheck.sound _ _ X).
Qed.
Lemma sample d st q:observed d st -> Bus.routed d st -> 0<=q<64 ->
 PipelineLoadSample.erased st q=false ->
 flag st (id (latch (row q)))=MemReadySelector.available st q.
Proof.
 intros H R Q F. pose proof (cert _ Q) as W. unfold test in W. rewrite Z2Nat.id in W by lia. cbv zeta in W.
 rewrite !andb_true_iff in W. destruct W as [[[[[[[[_ G] T] A] I] B] C] D] _].
 apply width_ok in G,T,A. apply drive_ok in B,C,D.
 assert (Zero:Select.good d st 1 (RV.lit 1 0) 0) by (split;[cbn;lia|reflexivity]).
 assert (One:Select.good d st 1 (RV.lit 1 1) 1) by (split;[cbn;lia|reflexivity]).
 change (flag st (id (clear q))=false) in F.
 unfold flag at 1. rewrite (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) D
   (tap_bit _ _ H _ _ _ G) Zero (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ C))),F.
 change (flag st (id (aux (row q)))=MemReadySelector.available st q).
 rewrite (PipelineWriteInput.no _ _ H R _ _ _ _ _ _ (input_ok _ I) C (width_of _ _ _ B) G F).
 unfold flag at 1. rewrite (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) B
   (tap_bit _ _ H _ _ _ T) One (PhysicalPc.get _ _ H _ _ _ _ A)).
 change (((if flag st (id (capture q)) then 1 else word st (id (saved q)))=?1) =
   (flag st (id (capture q)) || flag st (id (saved q)))).
 destruct (flag st (id (capture q)));reflexivity.
Qed.
Lemma clock init env s k q:DutTrace.legal init env s (S k) -> 0<=q<64 ->
 PipelineLoadSample.erased (fst(s k)) q=false ->
 flag (fst(s(S k))) (id (saved q))=MemReadySelector.available (fst(s k)) q.
Proof.
 intros L Q F.
 destruct (ExLoadMux.frame _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H R]].
 refine (eq_trans _ (sample _ _ q H R Q F)). destruct (DutEdge.at_edge _ _ _ _ L) as [g [J A]].
 pose proof (cert _ Q) as V. unfold test in V. rewrite Z2Nat.id in V by lia. cbv zeta in V.
 destruct (andb_prop _ _ V) as [V1 Z]. destruct (andb_prop _ _ V1) as [_ E].
 pose proof (PhysicalPc.get _ _ J _ _ _ _ (width_of _ _ _ (drive_ok _ _ _ _ E))) as [W X].
 pose proof (Pack.resize_same g (fst(s k)) 1 (op(latch(row q))) _ ltac:(lia) W X) as Y.
 pose proof (A _ _ _ (latch_ok _ _ Z) eq_refl eq_refl _ Y) as T.
 unfold flag,word. cbn [RV.lhs] in T. rewrite T. reflexivity.
Qed.
Theorem step init env s k q:DutTrace.legal init env s (S k) -> 0<=q<64 ->
 MemReadySelector.available (fst(s(S k))) q=false ->
 PipelineLoadSample.erased (fst(s k)) q=true \/ MemReadySelector.available (fst(s k)) q=false.
Proof.
 intros L Q A. destruct (PipelineLoadSample.erased (fst(s k)) q) eqn:F;[now left|].
 right. rewrite <-(clock _ _ _ _ _ L Q F). apply orb_false_iff in A. exact (proj2 A).
Qed.
End PipelineLoadPresent.
