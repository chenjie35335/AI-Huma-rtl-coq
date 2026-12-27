From Coq Require Import btauto.Btauto.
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

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutReadRoute HumaDutArbBus HumaDutReadTree.
From Huma Require Import HumaDutPtwNextHit HumaDutMatchFtqLogic HumaDutCapture HumaDutPrfEdge HumaDutCsrIrq.
Module PipelineLoadHeldMmLlcPins.
Record step:= Step { equalpin:link;sel:link;enable:link;data:link}.
Record lane:= Lane { outpin:link;inp:link;first:step;second:step;third:step}.
Definition ports i:=match i with
 | 0%nat => Lane (L 268608 871 1345) (L 278671 267 959) (Step (L 196182 111 569) (L 196183 130 426) (L 279454 132 686) (L 279452 132 685)) (Step (L 196184 132 676) (L 196186 247 68) (L 279450 250 35) (L 279449 250 34)) (Step (L 196187 250 25) (L 196188 254 10) (L 279447 267 455) (L 279446 267 454))
 | 1%nat => Lane (L 268609 871 1346) (L 277626 267 960) (Step (L 196189 111 570) (L 196190 130 427) (L 279443 132 688) (L 279442 132 687)) (Step (L 196191 132 677) (L 196192 247 69) (L 279440 250 37) (L 279439 250 36)) (Step (L 196193 250 26) (L 196195 254 11) (L 279436 267 457) (L 279435 267 456))
 | 2%nat => Lane (L 268610 871 1347) (L 277586 267 961) (Step (L 196196 111 571) (L 196197 130 428) (L 279433 132 690) (L 279432 132 689)) (Step (L 196198 132 678) (L 196200 247 70) (L 279430 250 39) (L 279428 250 38)) (Step (L 196201 250 27) (L 196202 254 12) (L 279426 267 459) (L 279425 267 458))
 | 3%nat => Lane (L 268611 871 1348) (L 277553 267 962) (Step (L 196203 111 572) (L 196204 130 429) (L 279423 132 692) (L 279422 132 691)) (Step (L 196205 132 679) (L 196206 247 71) (L 279419 250 41) (L 279418 250 40)) (Step (L 196207 250 28) (L 196209 254 13) (L 279416 267 461) (L 279415 267 460))
 | 4%nat => Lane (L 268612 871 1349) (L 277474 267 963) (Step (L 196210 111 573) (L 196211 130 430) (L 279413 132 694) (L 279412 132 693)) (Step (L 196212 132 680) (L 196214 247 72) (L 279410 250 43) (L 279409 250 42)) (Step (L 196215 250 29) (L 196216 254 14) (L 279406 267 463) (L 279405 267 462))
 | 5%nat => Lane (L 268613 871 1350) (L 277405 267 964) (Step (L 196217 111 574) (L 196218 130 431) (L 279403 132 696) (L 279402 132 695)) (Step (L 196219 132 681) (L 196220 247 73) (L 279400 250 45) (L 279399 250 44)) (Step (L 196221 250 30) (L 196223 254 15) (L 279397 267 465) (L 279396 267 464))
 | 6%nat => Lane (L 268614 871 1351) (L 277370 267 965) (Step (L 196224 111 575) (L 196225 130 432) (L 279394 132 698) (L 279392 132 697)) (Step (L 196226 132 682) (L 196228 247 74) (L 279390 250 47) (L 279389 250 46)) (Step (L 196229 250 31) (L 196230 254 16) (L 279387 267 467) (L 279386 267 466))
 | 7%nat => Lane (L 268615 871 1352) (L 277038 267 966) (Step (L 196231 111 576) (L 196232 130 433) (L 279384 132 700) (L 279383 132 699)) (Step (L 196233 132 683) (L 196234 247 75) (L 279381 250 49) (L 279380 250 48)) (Step (L 196235 250 32) (L 196237 254 17) (L 279377 267 469) (L 279376 267 468))
 | 8%nat => Lane (L 268616 871 1353) (L 277004 267 967) (Step (L 196238 111 577) (L 196239 130 434) (L 279374 132 702) (L 279373 132 701)) (Step (L 196240 132 684) (L 196242 247 76) (L 279370 250 51) (L 279369 250 50)) (Step (L 196243 250 33) (L 196244 254 18) (L 279367 267 471) (L 279366 267 470))
 | _ => Lane (L 0 0 0) (L 0 0 0) (Step (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0)) (Step (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0)) (Step (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0)) end.
Definition next i := if Nat.ltb i 8 then node (268609+Z.of_nat i) else RV.lit 4 0.
Definition check i x p acc src a b:=
 drives (equalpin x) 1 (if i=?0 then VExprUniOp VUniNot (node p) else VExprBinOp VBinEq (node p) (RV.lit 4 i)) /\
 drives (sel x) 1 (la (node acc) (op (equalpin x))) /\
 drives (enable x) 1 (VExprCond (op (sel x)) (RV.lit 1 1) a) /\
 drives (data x) 4 (VExprCond (op (sel x)) (node src) b).
Definition valid i:=let l:=ports i in let a:=first l in let b:=second l in let c:=third l in
 id (outpin l)=268608+Z.of_nat i /\ saves (outpin l) 4 (inp l) /\
 drives (inp l) 4 (VExprCond (op (enable c)) (op (data c)) (op (outpin l))) /\
 check (Z.of_nat i) a 196165 196167 268685 (node 196164) (next i) /\
 check (Z.of_nat i) b 196168 196170 197696 (op (enable a)) (op (data a)) /\
 check (Z.of_nat i) c 196171 196173 197711 (op (enable b)) (op (data b)).
Lemma checked i:(i<9)%nat -> valid i.
Proof. do 9 (destruct i;[intro;vm_compute;repeat split|]);lia. Qed.
End PipelineLoadHeldMmLlcPins.

