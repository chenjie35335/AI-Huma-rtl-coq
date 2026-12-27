From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutStore.
Import ListNotations NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutWbRobMask.
From Huma Require Import HumaDutStq.

From Huma Require Import HumaDutStqUpdate.
Import Stq.

From Huma Require Import HumaDutStqStaRows HumaDutStqDataRows.

From Huma Require Import HumaDutStqFastTypeQBPayloadPins.

From Huma Require Import HumaDutStqStaRows.
From Huma Require Import HumaDutResultCheck.
Module StqFastTypeQBDirectPins.

Import StqDataRows StqStaRows StqFastTypeQBPayloadPins (row_b,row_sound).
Local Opaque StqUpdate.port_at StqUpdate.all tab.
Definition links n :=nth (n-1)%nat [(Pin 117700 308 147);(Pin 117701 313 61);(Pin 117702 320 224);(Pin 117703 324 395);(Pin 117704 329 241);(Pin 117705 333 256);(Pin 117706 339 63);(Pin 117707 342 366);(Pin 117708 346 30);(Pin 117709 348 210);(Pin 117711 352 177);(Pin 117712 355 256);(Pin 117713 356 148);(Pin 117714 357 298);(Pin 117715 358 124);(Pin 117716 359 85);(Pin 117717 360 83);(Pin 117718 360 450);(Pin 117719 365 110);(Pin 117720 378 20);(Pin 117722 380 145);(Pin 117723 381 577);(Pin 117724 383 744);(Pin 117725 384 210);(Pin 117726 386 192);(Pin 117727 388 243);(Pin 117728 391 370);(Pin 117729 392 802);(Pin 117730 395 560);(Pin 117731 403 217);(Pin 117733 406 501);(Pin 117734 411 540);(Pin 117735 415 706);(Pin 117736 417 40);(Pin 117737 418 656);(Pin 117738 420 518);(Pin 117739 427 555);(Pin 117740 431 221);(Pin 117741 433 453);(Pin 117742 436 761);(Pin 117744 440 479);(Pin 117745 443 413);(Pin 117746 447 386);(Pin 117747 451 177);(Pin 117748 451 777);(Pin 117749 452 810);(Pin 117750 455 249);(Pin 117751 456 851);(Pin 117752 458 351);(Pin 117753 463 208);(Pin 117755 465 203);(Pin 117756 467 362);(Pin 117757 471 41);(Pin 117758 473 300);(Pin 117759 475 126);(Pin 117760 478 30);(Pin 117761 481 751);(Pin 117762 482 633);(Pin 117763 484 33);(Pin 117764 486 187);(Pin 117766 487 223);(Pin 117767 493 62);(Pin 117768 501 151)] (Pin 0 0 0).
Definition triple q :=let h:=gates q in join 3 2 (ref (hit2 h)) (join 2 1 (ref (hit1 h)) (ref (hit0 h))).
Definition front n := match n with O=>triple 0|S _=>ref (links n) end.
Definition next n:=VExprBinOp VBinBOr (front n) (triple (Z.of_nat (S n))).
Local Definition pages:=[308;313;320;324;329;333;339;342;346;348;352;355;356;357;358;359;360;360;365;378;380;381;383;384;386;388;391;392;395;403;406;411;415;417;418;420;427;431;433;436;440;443;447;451;451;452;455;456;458;463;465;467;471;473;475;478;481;482;484;486;487;493;501]%nat.
Local Definition mask:= Eval vm_compute in
 let zs:=map Z.of_nat pages in
 map (fun n=>existsb (Z.eqb (Z.of_nat n)) zs) (seq 0 (S (fold_right Nat.max O pages))).
Local Definition memo:=ResultCheck.cache mask.
Lemma checked : forallb (fun n=>row_b memo (links (S n)) 3 (next n)) (seq 0 63)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma step n : (n<63)%nat -> drives (links (S n)) 3 (next n).
Proof.
 intros N.
 pose proof (proj1 (forallb_forall _ _) checked n (proj2 (in_seq 63 0 n) ltac:(lia))) as K.
 cbv beta in K. apply row_sound in K. unfold StqUpdate.route_eq,memo in K. rewrite ResultCheck.cache_ok in K. exact K.
Qed.
End StqFastTypeQBDirectPins.
