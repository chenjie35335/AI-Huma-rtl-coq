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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
From Huma Require Import HumaDutStqHistory HumaDutStoreBus HumaDutStoreDecode
 HumaDutStoreDecodeData HumaDutLoadAddress.
From Huma Require Import HumaDutStqCommit HumaDutStqGates0 HumaDutStqGates1
  HumaDutStqEffects HumaDutLoadHistory HumaDutLoadFetch HumaDutLoadDecode
  HumaDutNpc HumaDutNpcRob HumaDutEdgeRetire.
Import StqTrace StqCommit StqHistory StqWrite.
From Huma Require Import HumaDutStqProtocol HumaDutReadRoute.
Import StqProtocol LoadLogic.
From Huma Require Import HumaDutSqWbd HumaDutSqCursor.
Import SqWbd SqCursor.
From Huma Require Import HumaDutSqGates.
Import SqGates.
From Huma Require Import HumaDutSqPrefix HumaDutCsrIrq HumaDutLdEnable HumaDutRobFlags.
From Huma Require Import HumaDutSqFlush HumaDutUpstream.
From Huma Require Import HumaDutDest HumaDutReclaim.
Import StqUpdate.
From Huma Require Import HumaDutSqNextEntries.
Import SqNextEntries.
From Huma Require Import HumaDutSqNextCert HumaDutSqNextAlloc.
Import SqNextCert SqNextAlloc.
From Huma Require Import HumaDutSqNextValid HumaDutSqNextFields HumaDutRetire.
Import SqNextValid.
From Huma Require Import HumaDutSqNormal HumaDutNoWrite HumaDutLdStep HumaDutRdStep HumaDutChecker
  HumaDutRead HumaDutReadLanes HumaDutReadZero HumaDutRetire HumaDutFetchLine HumaDutLdTrace HumaDutCapture0.
From Huma Require Import HumaDutMemStep HumaDutStqDataHistory HumaDutStqDataBridge.
From Huma Require Import HumaDutStqDataMem HumaDutSqNextPermit.
From Huma Require Import HumaDutSqNextMem HumaDutStqDataIssue HumaDutStqDataExecute.
From Huma Require Import HumaDutStqDataFinal.
From Huma Require Import HumaDutSqNextUpdate HumaDutSqNextDispatch HumaDutPriority HumaDutRobDonePhysical.
Import SqNextUpdate SqNextDispatch.
From Huma Require Import HumaDutSqNextReplay HumaDutSqNextWaveCert HumaDutSqNextWaves
 HumaDutSqNextMonitors HumaDutSqNextSignals HumaDutSqNextCollision.
From Huma Require Import HumaDutSqNextGeneration.
Import SqNextGeneration SqNextSignals.
From Huma Require Import HumaDutExLoadMux HumaDutExLoadArray HumaDutExLoadMeta
 HumaDutExLoadObserver HumaDutExLoadPort HumaDutExLoadQueue HumaDutExLoadResponse
 HumaDutExLoadFinal HumaDutReadZero HumaDutPc.
Import SqNextSensors SqNextSignals.
From Huma Require Import HumaDutLdOwnerRead.
Import LdOwnerRead.
From Huma Require Import HumaDutLdOwnerPins.
Import LdOwnerPins.
From Huma Require Import HumaDutLdOwnerPaths HumaDutLdOwnerHistory HumaDutLdOwnerUpdate HumaDutStqDataReg.
Import LdOwnerPaths LdOwnerHistory LdOwnerUpdate.
From Huma Require Import HumaDutMatchPath.
From Huma Require Import HumaDutLdOwnerMux.
Import LdOwnerMux.
From Huma Require Import HumaDutLdOwnerEnable HumaDutLdOwnerWinner.
Module LdOwnerMatrix.
Record decoder := Decoder { ready:pin; mask:pin; enable:pin; onehot:pin; free:pin;
 reduce:pin; active:pin; capacity:pin; offered:pin; allowed:pin; load:pin; atomic:pin;
 amo:pin; not_sc:pin; kind:pin }.
Record route := Route { go:pin; data:pin; union:pin }.
Record src := Source { slot:pin; rid:pin; ebit:pin; mdp:pin }.
Definition decoders := [
 Decoder (P 223847 455 302) (P 220563 415 883) (P 220539 413 56) (P 220562 134 111) (P 220537 378 78)
   (P 220538 406 674) (P 220199 103 171) (P 220536 365 178) (P 235779 848 1138) (P 220151 67 587)
   (P 220147 3 628) (P 220149 21 72) (P 220144 3 627) (P 220148 3 658) (P 235763 848 1122);
 Decoder (P 223826 455 301) (P 220534 415 881) (P 220510 413 55) (P 220533 134 109) (P 220508 378 77)
   (P 220509 406 673) (P 220197 103 155) (P 220507 365 177) (P 235779 848 1138) (P 220110 67 569)
   (P 220106 3 380) (P 220109 20 167) (P 220103 3 379) (P 220108 3 411) (P 235728 848 1087);
 Decoder (P 223807 455 300) (P 220505 415 879) (P 220481 413 54) (P 220504 134 107) (P 220479 378 76)
   (P 220480 406 672) (P 220195 103 134) (P 220478 365 176) (P 235779 848 1138) (P 220069 67 549)
   (P 220066 3 135) (P 220068 20 59) (P 220062 3 134) (P 220067 3 166) (P 235693 848 1052);
 Decoder (P 223786 455 299) (P 220477 415 877) (P 220453 413 53) (P 220476 134 105) (P 220451 378 75)
   (P 220452 406 671) (P 220193 103 110) (P 220450 365 175) (P 235779 848 1138) (P 220028 67 529)
   (P 220025 2 1296) (P 220027 19 152) (P 220022 2 1295) (P 220026 2 1327) (P 235658 848 1017);
 Decoder (P 223767 455 298) (P 220449 415 875) (P 220424 413 52) (P 220448 134 103) (P 220422 378 74)
   (P 220423 406 670) (P 220190 103 83) (P 220421 365 174) (P 235779 848 1138) (P 219987 67 509)
   (P 219984 2 1063) (P 219986 19 44) (P 219981 2 1062) (P 219985 2 1094) (P 235623 848 982);
 Decoder (P 223748 455 297) (P 220420 415 873) (P 220395 413 51) (P 220419 134 101) (P 220393 378 73)
   (P 220394 406 669) (P 220188 103 53) (P 220392 365 173) (P 235779 848 1138) (P 219947 67 489)
   (P 219943 2 836) (P 219945 18 143) (P 219940 2 835) (P 219944 2 867) (P 235588 848 947);
 Decoder (P 223729 453 8) (P 220391 415 871) (P 220367 413 50) (P 220390 134 99) (P 220364 378 72)
   (P 220365 406 668) (P 220186 103 20) (P 220363 365 172) (P 235779 848 1138) (P 219906 67 469)
   (P 219902 2 615) (P 219905 18 35) (P 219899 2 614) (P 219904 2 646) (P 235553 848 912);
 Decoder (P 223706 436 949) (P 220362 415 869) (P 220339 413 49) (P 220361 123 539) (P 220336 378 71)
   (P 220338 406 667) (P 220184 102 782) (P 220335 365 171) (P 235779 848 1138) (P 219865 67 449)
   (P 219862 2 400) (P 219864 17 345) (P 219858 2 399) (P 219863 2 431) (P 235518 848 877)].
Definition matrix := [
 [Route (P 225453 457 156) (P 225484 640 13) (P 225485 650 989);
  Route (P 225452 457 130) (P 225482 638 14) (P 225483 649 754);
  Route (P 225451 457 104) (P 225480 636 15) (P 225481 649 116);
  Route (P 225450 457 78) (P 225478 634 16) (P 225479 644 352);
  Route (P 225449 457 52) (P 225476 632 17) (P 225477 643 570);
  Route (P 225448 457 26) (P 225474 630 18) (P 225475 642 660);
  Route (P 225447 455 295) (P 225472 628 19) (P 225473 641 471);
  Route (P 225446 440 612) (P 225471 626 20) (P 225471 626 20)];
 [Route (P 225411 457 155) (P 225443 640 12) (P 225444 650 988);
  Route (P 225410 457 129) (P 225441 638 13) (P 225442 649 753);
  Route (P 225409 457 103) (P 225439 636 14) (P 225440 649 115);
  Route (P 225408 457 77) (P 225436 634 15) (P 225437 644 351);
  Route (P 225407 457 51) (P 225434 632 16) (P 225435 643 569);
  Route (P 225406 457 25) (P 225432 630 17) (P 225433 642 659);
  Route (P 225405 455 294) (P 225430 628 18) (P 225431 641 470);
  Route (P 225404 440 611) (P 225429 626 19) (P 225429 626 19)];
 [Route (P 225370 457 154) (P 225401 640 11) (P 225403 650 987);
  Route (P 225369 457 128) (P 225399 638 12) (P 225400 649 752);
  Route (P 225368 457 102) (P 225397 636 13) (P 225398 649 114);
  Route (P 225367 457 76) (P 225395 634 14) (P 225396 644 350);
  Route (P 225366 457 50) (P 225393 632 15) (P 225394 643 568);
  Route (P 225365 457 24) (P 225391 630 16) (P 225392 642 658);
  Route (P 225364 455 293) (P 225389 628 17) (P 225390 641 469);
  Route (P 225363 440 610) (P 225388 626 18) (P 225388 626 18)];
 [Route (P 225329 457 153) (P 225360 640 10) (P 225361 650 986);
  Route (P 225328 457 127) (P 225358 638 11) (P 225359 649 751);
  Route (P 225327 457 101) (P 225356 636 12) (P 225357 649 113);
  Route (P 225326 457 75) (P 225354 634 13) (P 225355 644 349);
  Route (P 225325 457 49) (P 225352 632 14) (P 225353 643 567);
  Route (P 225324 457 23) (P 225350 630 15) (P 225351 642 657);
  Route (P 225322 455 292) (P 225348 628 16) (P 225349 641 468);
  Route (P 225321 440 609) (P 225347 626 17) (P 225347 626 17)];
 [Route (P 225287 457 152) (P 225319 640 9) (P 225320 650 985);
  Route (P 225286 457 126) (P 225317 638 10) (P 225318 649 750);
  Route (P 225285 457 100) (P 225315 636 11) (P 225316 649 112);
  Route (P 225284 457 74) (P 225313 634 12) (P 225314 644 348);
  Route (P 225283 457 48) (P 225311 632 13) (P 225312 643 566);
  Route (P 225282 457 22) (P 225308 630 14) (P 225310 642 656);
  Route (P 225281 455 291) (P 225306 628 15) (P 225307 641 467);
  Route (P 225280 440 608) (P 225305 626 16) (P 225305 626 16)];
 [Route (P 225245 457 151) (P 225277 640 8) (P 225278 650 984);
  Route (P 225244 457 125) (P 225275 638 9) (P 225276 649 749);
  Route (P 225243 457 99) (P 225273 636 10) (P 225274 649 111);
  Route (P 225242 457 73) (P 225271 634 11) (P 225272 644 347);
  Route (P 225241 457 47) (P 225269 632 12) (P 225270 643 565);
  Route (P 225240 457 21) (P 225267 630 13) (P 225268 642 655);
  Route (P 225239 455 290) (P 225265 628 14) (P 225266 641 466);
  Route (P 225238 440 607) (P 225264 626 15) (P 225264 626 15)];
 [Route (P 225204 457 150) (P 225235 640 7) (P 225237 650 983);
  Route (P 225202 457 124) (P 225233 638 8) (P 225234 649 748);
  Route (P 225201 457 98) (P 225231 636 9) (P 225232 649 110);
  Route (P 225200 457 72) (P 225229 634 10) (P 225230 644 346);
  Route (P 225199 457 46) (P 225227 632 11) (P 225228 643 564);
  Route (P 225198 457 20) (P 225225 630 12) (P 225226 642 654);
  Route (P 225197 455 289) (P 225223 628 13) (P 225224 641 465);
  Route (P 225196 440 606) (P 225222 626 14) (P 225222 626 14)];
 [Route (P 225162 457 149) (P 225194 640 6) (P 225195 650 982);
  Route (P 225161 457 123) (P 225192 638 7) (P 225193 649 747);
  Route (P 225160 457 97) (P 225190 636 8) (P 225191 649 109);
  Route (P 225159 457 71) (P 225187 634 9) (P 225188 644 345);
  Route (P 225158 457 45) (P 225185 632 10) (P 225186 643 563);
  Route (P 225157 457 19) (P 225183 630 11) (P 225184 642 653);
  Route (P 225155 455 288) (P 225181 628 12) (P 225182 641 464);
  Route (P 225154 440 605) (P 225180 626 13) (P 225180 626 13)]].
Definition fields := [
 Source (P 220559 623 103) (P 220598 123 587) (P 220599 129 42) (P 235764 848 1123);
 Source (P 220530 623 102) (P 220593 120 260) (P 220595 123 586) (P 235729 848 1088);
 Source (P 220501 623 101) (P 220589 117 561) (P 220590 120 259) (P 235694 848 1053);
 Source (P 220473 623 100) (P 220585 113 106) (P 220586 117 560) (P 235659 848 1018);
 Source (P 220444 623 99) (P 220580 107 150) (P 220581 113 105) (P 235624 848 983);
 Source (P 220415 623 98) (P 220576 102 746) (P 220577 107 149) (P 235589 848 948);
 Source (P 220386 623 97) (P 220571 67 427) (P 220573 102 745) (P 235554 848 913);
 Source (P 220359 623 96) (P 220567 42 137) (P 220568 94 940) (P 235519 848 878)].
Definition la : RV.expr -> RV.expr -> RV.expr := VExprBinOp VBinLAnd.
Definition layout d i :=
 at_pin (ready d) 1 /\ at_pin (onehot d) 8 /\ at_pin (reduce d) 1 /\ at_pin (capacity d) 1 /\
 at_pin (offered d) 8 /\ at_pin (not_sc d) 1 /\ at_pin (kind d) 5 /\
 drives (load d) 1 (VExprBinOp VBinEq (ref (kind d)) (RV.lit 5 5)) /\
 drives (amo d) 1 (VExprBinOp VBinEq (ref (kind d)) (RV.lit 5 18)) /\
 drives (atomic d) 1 (la (ref (amo d)) (ref (not_sc d))) /\
 drives (allowed d) 1 (VExprBinOp VBinLOr (ref (load d)) (ref (atomic d))) /\
 drives (active d) 1 (la (slice (offered d) 8 i 1) (ref (allowed d))) /\
 drives (free d) 1 (la (ref (active d)) (ref (capacity d))) /\
 drives (enable d) 1 (la (ref (free d)) (ref (reduce d))) /\
 drives (mask d) 8 (VExprCond (ref (enable d)) (ref (onehot d)) (RV.lit 8 0)).
Definition indices := [7;6;5;4;3;2;1;0].
Lemma checked : Forall2 layout decoders indices.
Proof. do 8 (apply Forall2_cons;[vm_compute;repeat constructor|]);constructor. Qed.
Definition record_valid r :=
 at_pin (slot r) 6 /\ at_pin (rid r) 8 /\ at_pin (ebit r) 1 /\ at_pin (mdp r) 6.
Definition encode r :=
 join 20 7 (join 13 7 (ref (slot r)) (slice (rid r) 8 0 7)) (join 7 6 (ref (ebit r)) (ref (mdp r))).
Definition fill x :=
 let z := ref (go x) in let a := join 2 1 z z in let b := join 4 2 a a in
 let c := join 8 4 b b in join 20 16 b (join 16 8 c c).
Definition stage x i p :=
 let d := fst p in let r := snd p in record_valid r /\
 drives (go x) 1 (la (ref (ready d)) (slice (mask d) 8 i 1)) /\
 drives (data x) 20 (VExprBinOp VBinBAnd (encode r) (fill x)).
Definition lanes := List.combine decoders fields.
Fixpoint chain i xs ds {struct ds} := match xs,ds with
 | [x],[p] => stage x i p /\ union x = data x
 | x::y::tl,p::ps => stage x i p /\
   drives (union x) 20 (VExprBinOp VBinBOr (ref (union y)) (ref (data x))) /\ chain i (y::tl) ps
 | _,_ => False end.
Definition adapter x := (Branch (go x) (go x), Lane (go x) (go x) (go x) (go x)).
Definition certified r pair :=
 let i := fst pair in let xs := snd pair in 0<=i<8 /\ chain i xs lanes /\
 List.length xs = 8%nat /\ meta r = match xs with [] => en r | x::_ => union x end /\
 drives (en r) 1 (VExprUniOp VUniOr (merged_expr (map adapter xs))).

Definition shared :=
 let b42 := StqPack.bank 42 in
 let b67 := StqPack.bank 67 in
 let b94 := StqPack.bank 94 in
 let b102 := StqPack.bank 102 in
 let b107 := StqPack.bank 107 in
 let b113 := StqPack.bank 113 in
 let b117 := StqPack.bank 117 in
 let b120 := StqPack.bank 120 in
 let b123 := StqPack.bank 123 in
 let b129 := StqPack.bank 129 in
 let b440 := StqPack.bank 440 in
 let b455 := StqPack.bank 455 in
 let b457 := StqPack.bank 457 in
 let b460 := StqPack.bank 460 in
 let b623 := StqPack.bank 623 in
 let b626 := StqPack.bank 626 in
 let b628 := StqPack.bank 628 in
 let b630 := StqPack.bank 630 in
 let b632 := StqPack.bank 632 in
 let b634 := StqPack.bank 634 in
 let b636 := StqPack.bank 636 in
 let b638 := StqPack.bank 638 in
 let b640 := StqPack.bank 640 in
 let b641 := StqPack.bank 641 in
 let b642 := StqPack.bank 642 in
 let b643 := StqPack.bank 643 in
 let b644 := StqPack.bank 644 in
 let b649 := StqPack.bank 649 in
 let b650 := StqPack.bank 650 in
 let b848 := StqPack.bank 848 in
 fun p n => nth_error (
 if Z.of_nat p =? 42 then b42 else
 if Z.of_nat p =? 67 then b67 else
 if Z.of_nat p =? 94 then b94 else
 if Z.of_nat p =? 102 then b102 else
 if Z.of_nat p =? 107 then b107 else
 if Z.of_nat p =? 113 then b113 else
 if Z.of_nat p =? 117 then b117 else
 if Z.of_nat p =? 120 then b120 else
 if Z.of_nat p =? 123 then b123 else
 if Z.of_nat p =? 129 then b129 else
 if Z.of_nat p =? 440 then b440 else
 if Z.of_nat p =? 455 then b455 else
 if Z.of_nat p =? 457 then b457 else
 if Z.of_nat p =? 460 then b460 else
 if Z.of_nat p =? 623 then b623 else
 if Z.of_nat p =? 626 then b626 else
 if Z.of_nat p =? 628 then b628 else
 if Z.of_nat p =? 630 then b630 else
 if Z.of_nat p =? 632 then b632 else
 if Z.of_nat p =? 634 then b634 else
 if Z.of_nat p =? 636 then b636 else
 if Z.of_nat p =? 638 then b638 else
 if Z.of_nat p =? 640 then b640 else
 if Z.of_nat p =? 641 then b641 else
 if Z.of_nat p =? 642 then b642 else
 if Z.of_nat p =? 643 then b643 else
 if Z.of_nat p =? 644 then b644 else
 if Z.of_nat p =? 649 then b649 else
 if Z.of_nat p =? 650 then b650 else
 if Z.of_nat p =? 848 then b848 else
 StqPack.bank p) n.
Lemma shared_ok p n : shared p n = row_at cells p n.
Proof.
  unfold shared. enough (forall p, nth_error (StqPack.bank p) n = row_at cells p n) as T.
  { repeat match goal with
    | |- context[if Z.of_nat p =? ?k then _ else _] =>
      destruct (Z.of_nat p =? k) eqn:?; [replace p with (Z.to_nat k) by
        (match goal with E : (Z.of_nat p =? k) = true |- _ => apply Z.eqb_eq in E;rewrite <- E,Nat2Z.id;reflexivity end);apply T|]
    end. apply T. }
  clear p. intro p. unfold StqPack.bank,row_at. destruct (nth_error cells p) as [s|];[destruct (RV.decode s)|];
    try reflexivity;destruct n;reflexivity.
Qed.
Definition fast_record_valid f r :=
 member f (slot r) 6 /\ member f (rid r) 8 /\ member f (ebit r) 1 /\ member f (mdp r) 6.
Definition fast_stage f x i p :=
 let d := fst p in let r := snd p in fast_record_valid f r /\
 route_eq f (go x) 1 (la (ref (ready d)) (slice (mask d) 8 i 1)) /\
 route_eq f (data x) 20 (VExprBinOp VBinBAnd (encode r) (fill x)).
Fixpoint fast_chain f i xs ds {struct ds} := match xs,ds with
 | [x],[p] => fast_stage f x i p /\ union x = data x
 | x::y::tl,p::ps => fast_stage f x i p /\
   route_eq f (union x) 20 (VExprBinOp VBinBOr (ref (union y)) (ref (data x))) /\ fast_chain f i (y::tl) ps
 | _,_ => False end.
Definition fast_certified f r pair :=
 let i := fst pair in let xs := snd pair in 0<=i<8 /\ fast_chain f i xs lanes /\
 List.length xs = 8%nat /\ meta r = match xs with [] => en r | x::_ => union x end /\
 route_eq f (en r) 1 (VExprUniOp VUniOr (merged_expr (map adapter xs))).

Fixpoint batch f rs pairs := match rs,pairs with
 | [],[] => True
 | r::ts,a::ps => fast_certified f r a /\ batch f ts ps
 | _,_ => False end.
Lemma checked_fast : batch shared LdOwnerPaths.lanes (List.combine indices matrix).
Proof. vm_compute. do 8 (split;[repeat constructor;discriminate|]). constructor. Qed.
Lemma lift_stage x i p : fast_stage shared x i p -> stage x i p.
Proof.
 unfold fast_stage,fast_record_valid,member,route_eq. intros T. repeat rewrite shared_ok in T. exact T.
Qed.
Lemma lift_chain i xs ps : fast_chain shared i xs ps -> chain i xs ps.
Proof.
 revert xs. induction ps as [|p ps IH];intros [|x [|y tl]];cbn [fast_chain chain];try contradiction.
 - destruct ps;[intros [P Q];exact (conj (lift_stage _ _ _ P) Q)|contradiction].
 - intros [P [Q R]]. unfold route_eq in Q. rewrite shared_ok in Q.
   exact (conj (lift_stage _ _ _ P) (conj Q (IH _ R))).
Qed.
Lemma lift_batch rs ps : batch shared rs ps -> Forall2 certified rs ps.
Proof.
 revert ps. induction rs as [|r rs IH];intros [|[i xs] ps] T;try contradiction;[constructor|].
 destruct T as [[A [B [C [D E]]]] F]. unfold route_eq in E. rewrite shared_ok in E.
 constructor;[exact (conj A (conj (lift_chain _ _ _ B) (conj C (conj D E))))|exact (IH _ F)].
Qed.
Lemma validated : Forall2 certified LdOwnerPaths.lanes (List.combine indices matrix).
Proof. exact (lift_batch _ _ checked_fast). Qed.
End LdOwnerMatrix.
