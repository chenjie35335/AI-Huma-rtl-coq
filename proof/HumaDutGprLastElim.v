From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutPc
 HumaDutStateNextRefine HumaDutStateNextOverwrite HumaDutStateNextCollision
 HumaDutArb HumaDutArbWriter HumaDutArbHistory HumaDutArbResults HumaDutArbReplay HumaDutPrfWriter.
From Huma Require Import HumaDutStateNextTimeline HumaDutStateNextVisible
 HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutWbRobOrigin HumaDutWbRobRetained
 HumaDutRobDonePhysical HumaDutRobDoneCursor HumaDutRobDonePort HumaDutMatchDispatch.
From Huma Require Import HumaDutStateNextOwner HumaDutStateNextProducer HumaDutWbRobEdge
  HumaDutWbRobAlloc HumaDutWbRobTagTrace HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutStateNextLocal HumaDutStateNextAge HumaDutStateNextInvariant
 HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite
 HumaDutWbRobEnqueue HumaDutWbRobOwned HumaDutWbRobDispatch HumaDutWbRobGeneration
 HumaDutWbRobHistory HumaDutWbRobOrdinary HumaDutRobDoneEnqueue HumaDutRobDoneRetention
 HumaDutRobDoneAllocation HumaDutRobDoneSurvivor HumaDutRobDoneHistory.
From Huma Require Import HumaDutWbRobMask HumaDutGprOrigin HumaDutGprOriginCert
 HumaDutGprOriginMatch HumaDutMatchDecode HumaDutTrapLogic HumaDutReadRoute.
From Huma Require Import HumaDutGprPermitTree.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchReplay HumaDutGprPermitEval
 HumaDutMatchPath HumaDutMatchMux HumaDutGprCommit HumaDutWb.
From Huma Require Import HumaDutGprPermitFlow HumaDutGprPermitPins HumaDutGprPermit
 HumaDutMatchRoutes HumaDutGprOriginLink HumaDutReclaim HumaDutArbKill HumaDutCsrIrq.
Import GprPermitTree GprPermitFast GprPermitEval.
From Huma Require Import HumaDutGprPositiveMask.
Module GprLastElim.
Import WbRobMask.
Inductive path := Imm (u:link) | And (l:link) (logicbit rev:bool) (r:tap) (u:path).
Definition top p:=match p with Imm u=>u | And l _ _ _ _=>l end.
Definition gate (logicbit:bool) := if logicbit then la else GprPermitTree.band.
Fixpoint check f k p :=
 match p with
 | Imm l=> (id l=?k) && shape_b f l 1
 | And l logicbit rev r u=>
    let a:=op (top u) in let b:=tap_expr 1 r in
    check f k u && GprPermitFast.proper_b f r &&
    drives_b f l 1 (if rev then gate logicbit b a else gate logicbit a b)
 end.
Definition paths:=[
 (And (L 170326 385 155) false false (Tap 170323 1 None 383 1003)
    (And (L 170319 132 746) false false (Tap 170315 1 None 15 98)
    (And (L 170307 130 482) false true (Tap 256533 8 (Some 0) 863 451)
    (And (L 168011 129 48) true false (Tap 168010 1 None 2 227)
    (And (L 168005 123 594) true false (Tap 256305 1 None 863 223)
    (And (L 167998 120 287) true false (Tap 167997 1 None 2 294)
    (And (L 167994 117 570) true false (Tap 167987 1 None 2 334)
    (And (L 167979 113 116) true false (Tap 256321 1 None 863 239)
    (And (L 167973 107 164) true false (Tap 167967 1 None 2 337)
    (And (L 167960 102 775) true false (Tap 167949 1 None 2 336)
    (And (L 167940 67 436) true false (Tap 167934 1 None 2 335)
    (And (L 167931 17 311) true true (Tap 167929 1 None 2 331)
    (Imm (L 256327 863 245))))))))))))));
 (And (L 170823 385 156) false false (Tap 170820 1 None 383 1004)
    (And (L 170816 132 802) false false (Tap 170812 1 None 110 454)
    (And (L 170804 130 538) false true (Tap 256533 8 (Some 1) 863 451)
    (And (L 168244 129 104) true false (Tap 168236 1 None 2 436)
    (And (L 168225 123 650) true false (Tap 256334 1 None 863 252)
    (And (L 168215 120 358) true false (Tap 168204 1 None 2 504)
    (And (L 168203 117 622) true false (Tap 168201 1 None 2 546)
    (And (L 168194 114 6) true false (Tap 256350 1 None 863 268)
    (And (L 168188 107 243) true false (Tap 168183 1 None 2 549)
    (And (L 168178 103 13) true false (Tap 168175 1 None 2 548)
    (And (L 168169 67 456) true false (Tap 168158 1 None 2 547)
    (And (L 168153 18 1) true true (Tap 168142 1 None 2 543)
    (Imm (L 256356 863 274))))))))))))));
 (And (L 171430 385 157) false false (Tap 171428 1 None 383 1005)
    (And (L 171426 132 809) false false (Tap 171424 1 None 110 455)
    (And (L 171420 130 548) false true (Tap 256533 8 (Some 2) 863 451)
    (And (L 168352 129 117) true false (Tap 168351 1 None 2 651)
    (And (L 168350 123 666) true false (Tap 256363 1 None 863 281)
    (And (L 168346 120 389) true false (Tap 168340 1 None 2 720)
    (And (L 168334 117 647) true false (Tap 168330 1 None 2 764)
    (And (L 168329 114 33) true false (Tap 256379 1 None 863 297)
    (And (L 168328 107 277) true false (Tap 168327 1 None 2 767)
    (And (L 168326 103 46) true false (Tap 168325 1 None 2 766)
    (And (L 168320 67 476) true false (Tap 168314 1 None 2 765)
    (And (L 168309 18 109) true true (Tap 168306 1 None 2 761)
    (Imm (L 256385 863 303))))))))))))));
 (And (L 171944 385 158) false false (Tap 171941 1 None 383 1006)
    (And (L 171937 132 813) false false (Tap 171934 1 None 110 456)
    (And (L 171926 130 555) false true (Tap 256533 8 (Some 3) 863 451)
    (And (L 168462 129 124) true false (Tap 168461 1 None 2 872)
    (And (L 168459 123 673) true false (Tap 256392 1 None 863 310)
    (And (L 168458 120 405) true false (Tap 168457 1 None 2 942)
    (And (L 168456 117 657) true false (Tap 168450 1 None 2 988)
    (And (L 168444 114 42) true false (Tap 256408 1 None 863 326)
    (And (L 168439 107 308) true false (Tap 168436 1 None 2 991)
    (And (L 168435 103 76) true false (Tap 168434 1 None 2 990)
    (And (L 168433 67 496) true false (Tap 168432 1 None 2 989)
    (And (L 168430 19 10) true true (Tap 168423 1 None 2 985)
    (Imm (L 256414 863 332))))))))))))));
 (And (L 172506 385 159) false false (Tap 172505 1 None 383 1007)
    (And (L 172500 132 817) false false (Tap 172495 1 None 110 457)
    (And (L 172486 130 559) false true (Tap 256533 8 (Some 4) 863 451)
    (And (L 168710 129 131) true false (Tap 168708 1 None 2 1099)
    (And (L 168706 123 680) true false (Tap 256421 1 None 863 339)
    (And (L 168704 120 418) true false (Tap 168702 1 None 2 1170)
    (And (L 168700 117 667) true false (Tap 168698 1 None 2 1218)
    (And (L 168696 114 51) true false (Tap 256437 1 None 863 355)
    (And (L 168693 107 336) true false (Tap 168691 1 None 2 1221)
    (And (L 168689 103 103) true false (Tap 168687 1 None 2 1220)
    (And (L 168685 67 516) true false (Tap 168683 1 None 2 1219)
    (And (L 168681 19 118) true true (Tap 168679 1 None 2 1215)
    (Imm (L 256443 863 361))))))))))))));
 (And (L 173158 385 160) false false (Tap 173150 1 None 383 1008)
    (And (L 173144 132 821) false false (Tap 173133 1 None 110 458)
    (And (L 173110 130 563) false true (Tap 256533 8 (Some 5) 863 451)
    (And (L 168868 129 135) true false (Tap 168864 1 None 2 1332)
    (And (L 168860 123 687) true false (Tap 256450 1 None 863 368)
    (And (L 168856 120 428) true false (Tap 168852 1 None 3 4)
    (And (L 168848 117 677) true false (Tap 168845 1 None 3 54)
    (And (L 168842 114 60) true false (Tap 256466 1 None 863 384)
    (And (L 168838 107 361) true false (Tap 168835 1 None 3 57)
    (And (L 168831 103 127) true false (Tap 168827 1 None 3 56)
    (And (L 168823 67 536) true false (Tap 168819 1 None 3 55)
    (And (L 168814 20 25) true true (Tap 168811 1 None 3 51)
    (Imm (L 256472 863 390))))))))))))));
 (And (L 173814 385 161) false false (Tap 173806 1 None 383 1009)
    (And (L 173799 132 825) false false (Tap 173793 1 None 110 459)
    (And (L 173780 130 567) false true (Tap 256533 8 (Some 6) 863 451)
    (And (L 169026 129 139) true false (Tap 169022 1 None 3 171)
    (And (L 169019 123 691) true false (Tap 256479 1 None 863 397)
    (And (L 169015 120 435) true false (Tap 169011 1 None 3 244)
    (And (L 169007 117 687) true false (Tap 169003 1 None 3 296)
    (And (L 168999 114 69) true false (Tap 256495 1 None 863 413)
    (And (L 168995 107 383) true false (Tap 168991 1 None 3 299)
    (And (L 168987 103 148) true false (Tap 168982 1 None 3 298)
    (And (L 168977 67 556) true false (Tap 168974 1 None 3 297)
    (And (L 168971 20 133) true true (Tap 168967 1 None 3 293)
    (Imm (L 256501 863 419))))))))))))));
 (And (L 174896 385 162) false false (Tap 174893 1 None 383 1010)
    (And (L 174885 132 829) false false (Tap 174883 1 None 110 460)
    (And (L 174862 130 571) false true (Tap 256533 8 (Some 7) 863 451)
    (And (L 169189 129 143) true false (Tap 169185 1 None 3 416)
    (And (L 169181 123 695) true false (Tap 256508 1 None 863 426)
    (And (L 169178 120 439) true false (Tap 169174 1 None 3 490)
    (And (L 169170 117 694) true false (Tap 169167 1 None 3 543)
    (And (L 169164 114 75) true false (Tap 256524 1 None 863 442)
    (And (L 169158 107 396) true false (Tap 169154 1 None 3 546)
    (And (L 169150 103 166) true false (Tap 169146 1 None 3 545)
    (And (L 169142 67 575) true false (Tap 169138 1 None 3 544)
    (And (L 169134 21 39) true true (Tap 169131 1 None 3 540)
    (Imm (L 256530 863 448))))))))))))))].
Definition lane i:= nth i paths (Imm (L 0 0 0)).
Definition ps:list nat:=[2;3;15;17;18;19;20;21;67;102;103;107;110;113;114;117;120;123;129;130;132;383;385;863]%nat.
Definition immpin i:=MatchDecodeBus.dkey i+20.
Lemma cert : let f:=cache ps in forallb (fun i=>check f (immpin i) (lane i)) (seq 0 8)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma pins i : (i<8)%nat -> check (cache ps) (immpin i) (lane i)=true.
Proof. intro I. exact (proj1 (forallb_forall _ _) cert i (proj2 (in_seq 8 0 i) ltac:(lia))). Qed.
End GprLastElim.
