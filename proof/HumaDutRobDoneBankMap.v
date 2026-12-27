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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutStq HumaDutStqPack HumaDutSqNextCert HumaDutSqNextAlloc
 HumaDutRobDoneTally HumaDutRobDoneDispatch HumaDutRobDonePort.
Module RobBankMap.
Import Stq.
Record stage := Step { cmp:pin; select:pin; we:pin; line:pin }.
Definition zero := Pin 0 0 0.
Definition pulse i := nth i [58806;58809;58812;58816;58819;58822;58825;58828] 0.
Definition source i o := Tap (nth i RobDispatch.destination 0) 8 (Some o)
  (nth i [42;67;102;107;113;117;120;123]%nat 0%nat)
  (nth i [137;427;746;150;106;561;260;587]%nat 0%nat).
Definition paths := [
 [
  Step (Pin 58683 94 931) (Pin 58684 444 15) (Pin 322241 447 415) (Pin 322239 447 413);
  Step (Pin 58685 102 736) (Pin 58686 456 875) (Pin 322238 458 377) (Pin 322236 458 375);
  Step (Pin 58687 107 140) (Pin 58688 459 56) (Pin 322235 463 358) (Pin 322233 463 356);
  Step (Pin 58689 113 96) (Pin 58690 459 116) (Pin 322232 465 226) (Pin 322230 465 224);
  Step (Pin 58692 117 551) (Pin 58693 459 176) (Pin 322229 468 14) (Pin 322227 468 12);
  Step (Pin 58694 120 250) (Pin 58695 459 236) (Pin 322226 471 68) (Pin 322224 471 66);
  Step (Pin 58696 123 577) (Pin 58697 460 9) (Pin 322223 473 325) (Pin 322221 473 323);
  Step (Pin 58698 129 33) (Pin 58699 460 69) (Pin 322220 475 293) (Pin 322218 475 291)];
 [
  Step (Pin 58700 94 932) (Pin 58701 444 16) (Pin 322217 447 418) (Pin 322215 447 416);
  Step (Pin 58703 102 737) (Pin 58704 456 876) (Pin 322214 458 380) (Pin 322212 458 378);
  Step (Pin 58705 107 141) (Pin 58706 459 57) (Pin 322211 463 361) (Pin 322209 463 359);
  Step (Pin 58707 113 97) (Pin 58708 459 117) (Pin 322208 465 229) (Pin 322206 465 227);
  Step (Pin 58709 117 552) (Pin 58710 459 177) (Pin 322205 468 17) (Pin 322203 468 15);
  Step (Pin 58711 120 251) (Pin 58712 459 237) (Pin 322202 471 71) (Pin 322200 471 69);
  Step (Pin 58714 123 578) (Pin 58715 460 10) (Pin 322199 473 328) (Pin 322197 473 326);
  Step (Pin 58716 129 34) (Pin 58717 460 70) (Pin 322196 475 296) (Pin 322194 475 294)];
 [
  Step (Pin 58718 94 933) (Pin 58719 444 17) (Pin 322193 447 421) (Pin 322191 447 419);
  Step (Pin 58720 102 738) (Pin 58721 456 877) (Pin 322190 458 383) (Pin 322188 458 381);
  Step (Pin 58722 107 142) (Pin 58723 459 58) (Pin 322187 463 364) (Pin 322185 463 362);
  Step (Pin 58725 113 98) (Pin 58726 459 118) (Pin 322184 465 232) (Pin 322182 465 230);
  Step (Pin 58727 117 553) (Pin 58728 459 178) (Pin 322181 468 20) (Pin 322179 468 18);
  Step (Pin 58729 120 252) (Pin 58730 459 238) (Pin 322178 471 74) (Pin 322176 471 72);
  Step (Pin 58731 123 579) (Pin 58732 460 11) (Pin 322175 473 331) (Pin 322173 473 329);
  Step (Pin 58733 129 35) (Pin 58734 460 71) (Pin 322172 475 299) (Pin 322170 475 297)];
 [
  Step (Pin 58736 94 934) (Pin 58737 444 18) (Pin 322169 447 424) (Pin 322167 447 422);
  Step (Pin 58738 102 739) (Pin 58739 456 878) (Pin 322166 458 386) (Pin 322164 458 384);
  Step (Pin 58740 107 143) (Pin 58741 459 59) (Pin 322163 463 367) (Pin 322161 463 365);
  Step (Pin 58742 113 99) (Pin 58743 459 119) (Pin 322160 465 235) (Pin 322158 465 233);
  Step (Pin 58744 117 554) (Pin 58745 459 179) (Pin 322157 468 23) (Pin 322155 468 21);
  Step (Pin 58747 120 253) (Pin 58748 459 239) (Pin 322154 471 77) (Pin 322152 471 75);
  Step (Pin 58749 123 580) (Pin 58750 460 12) (Pin 322151 473 334) (Pin 322149 473 332);
  Step (Pin 58751 129 36) (Pin 58752 460 72) (Pin 322148 475 302) (Pin 322146 475 300)];
 [
  Step (Pin 58753 94 935) (Pin 58754 444 19) (Pin 322145 447 427) (Pin 322143 447 425);
  Step (Pin 58755 102 740) (Pin 58756 456 879) (Pin 322142 458 389) (Pin 322140 458 387);
  Step (Pin 58758 107 144) (Pin 58759 459 60) (Pin 322139 463 370) (Pin 322137 463 368);
  Step (Pin 58760 113 100) (Pin 58761 459 120) (Pin 322136 465 238) (Pin 322134 465 236);
  Step (Pin 58762 117 555) (Pin 58763 459 180) (Pin 322133 468 26) (Pin 322131 468 24);
  Step (Pin 58764 120 254) (Pin 58765 459 240) (Pin 322130 471 80) (Pin 322128 471 78);
  Step (Pin 58766 123 581) (Pin 58767 460 13) (Pin 322127 473 337) (Pin 322125 473 335);
  Step (Pin 58769 129 37) (Pin 58770 460 73) (Pin 322124 475 305) (Pin 322122 475 303)];
 [
  Step (Pin 58771 94 936) (Pin 58772 444 20) (Pin 322121 447 430) (Pin 322119 447 428);
  Step (Pin 58773 102 741) (Pin 58774 456 880) (Pin 322118 458 392) (Pin 322116 458 390);
  Step (Pin 58775 107 145) (Pin 58776 459 61) (Pin 322115 463 373) (Pin 322113 463 371);
  Step (Pin 58777 113 101) (Pin 58778 459 121) (Pin 322112 465 241) (Pin 322110 465 239);
  Step (Pin 58780 117 556) (Pin 58781 459 181) (Pin 322109 468 29) (Pin 322107 468 27);
  Step (Pin 58782 120 255) (Pin 58783 459 241) (Pin 322106 471 83) (Pin 322104 471 81);
  Step (Pin 58784 123 582) (Pin 58785 460 14) (Pin 322103 473 340) (Pin 322101 473 338);
  Step (Pin 58786 129 38) (Pin 58787 460 74) (Pin 322100 475 308) (Pin 322098 475 306)];
 [
  Step (Pin 58788 94 937) (Pin 58789 444 21) (Pin 322097 447 433) (Pin 322095 447 431);
  Step (Pin 58791 102 742) (Pin 58792 456 881) (Pin 322094 458 395) (Pin 322092 458 393);
  Step (Pin 58793 107 146) (Pin 58794 459 62) (Pin 322091 463 376) (Pin 322088 463 374);
  Step (Pin 58795 113 102) (Pin 58796 459 122) (Pin 322087 465 244) (Pin 322085 465 242);
  Step (Pin 58797 117 557) (Pin 58798 459 182) (Pin 322084 468 32) (Pin 322082 468 30);
  Step (Pin 58799 120 256) (Pin 58800 459 242) (Pin 322081 471 86) (Pin 322079 471 84);
  Step (Pin 58802 123 583) (Pin 58803 460 15) (Pin 322078 473 343) (Pin 322076 473 341);
  Step (Pin 58804 129 39) (Pin 58805 460 75) (Pin 322075 475 311) (Pin 322073 475 309)];
 [
  Step (Pin 58807 94 938) (Pin 58808 444 22) (Pin 322072 447 436) (Pin 322070 447 434);
  Step (Pin 58810 102 743) (Pin 58811 456 882) (Pin 322069 458 398) (Pin 322067 458 396);
  Step (Pin 58813 107 147) (Pin 58814 459 63) (Pin 322066 463 379) (Pin 322064 463 377);
  Step (Pin 58817 113 103) (Pin 58818 459 123) (Pin 322063 465 247) (Pin 322061 465 245);
  Step (Pin 58820 117 558) (Pin 58821 459 183) (Pin 322060 468 35) (Pin 322058 468 33);
  Step (Pin 58823 120 257) (Pin 58824 459 243) (Pin 322057 471 89) (Pin 322055 471 87);
  Step (Pin 58826 123 584) (Pin 58827 460 16) (Pin 322054 473 346) (Pin 322052 473 344);
  Step (Pin 58829 129 40) (Pin 58830 460 76) (Pin 322051 475 314) (Pin 322049 475 312)]].
Definition compares := [
 [
  (Pin 59073 478 205);
  (Pin 59319 478 206);
  (Pin 59565 478 207);
  (Pin 59805 478 208);
  (Pin 60044 478 209);
  (Pin 60283 478 210);
  (Pin 60523 478 211);
  (Pin 60761 478 212);
  (Pin 61008 478 213);
  (Pin 61252 478 214);
  (Pin 61492 478 215);
  (Pin 61731 478 216);
  (Pin 61970 478 217);
  (Pin 62210 478 218);
  (Pin 62452 478 219);
  (Pin 62696 478 220)];
 [
  (Pin 62939 478 221);
  (Pin 63178 478 222);
  (Pin 63417 478 223);
  (Pin 63657 478 224);
  (Pin 63896 478 225);
  (Pin 64139 478 226);
  (Pin 64385 478 227);
  (Pin 64626 478 228);
  (Pin 64864 478 229);
  (Pin 65103 478 230);
  (Pin 65343 478 231);
  (Pin 65582 478 232);
  (Pin 65840 478 233);
  (Pin 66090 478 234);
  (Pin 66336 478 235);
  (Pin 66574 478 236)];
 [
  (Pin 66818 478 237);
  (Pin 67065 478 238);
  (Pin 67311 478 239);
  (Pin 67557 478 240);
  (Pin 67803 478 241);
  (Pin 68049 478 242);
  (Pin 68295 478 243);
  (Pin 68541 478 244);
  (Pin 68785 478 245);
  (Pin 69032 478 246);
  (Pin 69278 478 247);
  (Pin 69522 478 248);
  (Pin 69769 478 249);
  (Pin 70015 478 250);
  (Pin 70261 478 251);
  (Pin 70507 478 252)];
 [
  (Pin 70751 478 253);
  (Pin 70997 478 254);
  (Pin 71243 478 255);
  (Pin 71489 478 256);
  (Pin 71735 478 257);
  (Pin 71981 478 258);
  (Pin 72227 478 259);
  (Pin 72473 478 260);
  (Pin 72713 478 261);
  (Pin 72951 478 262);
  (Pin 73196 478 263);
  (Pin 73437 478 264);
  (Pin 73674 478 265);
  (Pin 73918 478 266);
  (Pin 74160 478 267);
  (Pin 74406 478 268)];
 [
  (Pin 74650 478 269);
  (Pin 74887 478 270);
  (Pin 75128 478 271);
  (Pin 75368 478 272);
  (Pin 75607 478 273);
  (Pin 75851 478 274);
  (Pin 76097 478 275);
  (Pin 76330 478 276);
  (Pin 76570 478 277);
  (Pin 76801 478 278);
  (Pin 77036 478 279);
  (Pin 77270 478 280);
  (Pin 77504 478 281);
  (Pin 77738 478 282);
  (Pin 77971 478 283);
  (Pin 78203 478 284)];
 [
  (Pin 78435 478 285);
  (Pin 78666 478 286);
  (Pin 78901 478 287);
  (Pin 79135 478 288);
  (Pin 79370 478 289);
  (Pin 79613 478 290);
  (Pin 79857 478 291);
  (Pin 80098 478 292);
  (Pin 80340 478 293);
  (Pin 80582 478 294);
  (Pin 80823 478 295);
  (Pin 81064 478 296);
  (Pin 81308 478 297);
  (Pin 81552 478 298);
  (Pin 81796 478 299);
  (Pin 82040 478 300)];
 [
  (Pin 82281 478 301);
  (Pin 82522 478 302);
  (Pin 82766 478 303);
  (Pin 83011 478 304);
  (Pin 83255 478 305);
  (Pin 83500 478 306);
  (Pin 83745 478 307);
  (Pin 83998 478 308);
  (Pin 84241 478 309);
  (Pin 84486 478 310);
  (Pin 84728 478 311);
  (Pin 84973 478 312);
  (Pin 85216 478 313);
  (Pin 85460 478 314);
  (Pin 85704 478 315);
  (Pin 85948 478 316)];
 [
  (Pin 86192 478 317);
  (Pin 86436 478 318);
  (Pin 86678 478 319);
  (Pin 86922 478 320);
  (Pin 87166 478 321);
  (Pin 87410 478 322);
  (Pin 87655 478 323);
  (Pin 87898 478 324);
  (Pin 88142 478 325);
  (Pin 88386 478 326);
  (Pin 88629 478 327);
  (Pin 88872 478 328);
  (Pin 89116 478 329);
  (Pin 89360 478 330);
  (Pin 89604 478 331);
  (Pin 89866 478 332)]].
Definition link b i := nth i (nth b paths []) (Step zero zero zero zero).
Definition target b l := nth l (nth b compares []) zero.
Definition enable b l := SqNextAlloc.fresh (SqNextAlloc.route b l).
Definition previous f b n w := match n with
  | O => RV.lit w 0
  | S i => node (id (f (link b i))) end.
Definition equals w e x := if Nat.eqb x 0 then VExprUniOp VUniNot e
  else VExprBinOp VBinEq e (RV.lit w (Z.of_nat x)).
Definition both a b := VExprBinOp VBinLAnd (node a) (node b).
Definition choose b i := VExprCond (node (id (select (link b i)))).
Definition cache :=
 let b94 := StqPack.bank 94 in
 let b102 := StqPack.bank 102 in
 let b107 := StqPack.bank 107 in
 let b113 := StqPack.bank 113 in
 let b117 := StqPack.bank 117 in
 let b120 := StqPack.bank 120 in
 let b123 := StqPack.bank 123 in
 let b129 := StqPack.bank 129 in
 let b444 := StqPack.bank 444 in
 let b447 := StqPack.bank 447 in
 let b456 := StqPack.bank 456 in
 let b458 := StqPack.bank 458 in
 let b459 := StqPack.bank 459 in
 let b460 := StqPack.bank 460 in
 let b463 := StqPack.bank 463 in
 let b465 := StqPack.bank 465 in
 let b468 := StqPack.bank 468 in
 let b471 := StqPack.bank 471 in
 let b473 := StqPack.bank 473 in
 let b475 := StqPack.bank 475 in
 let b478 := StqPack.bank 478 in
 let b481 := StqPack.bank 481 in
 let b482 := StqPack.bank 482 in
 fun p n => nth_error (
  if Z.of_nat p =? 94 then b94 else
  if Z.of_nat p =? 102 then b102 else
  if Z.of_nat p =? 107 then b107 else
  if Z.of_nat p =? 113 then b113 else
  if Z.of_nat p =? 117 then b117 else
  if Z.of_nat p =? 120 then b120 else
  if Z.of_nat p =? 123 then b123 else
  if Z.of_nat p =? 129 then b129 else
  if Z.of_nat p =? 444 then b444 else
  if Z.of_nat p =? 447 then b447 else
  if Z.of_nat p =? 456 then b456 else
  if Z.of_nat p =? 458 then b458 else
  if Z.of_nat p =? 459 then b459 else
  if Z.of_nat p =? 460 then b460 else
  if Z.of_nat p =? 463 then b463 else
  if Z.of_nat p =? 465 then b465 else
  if Z.of_nat p =? 468 then b468 else
  if Z.of_nat p =? 471 then b471 else
  if Z.of_nat p =? 473 then b473 else
  if Z.of_nat p =? 475 then b475 else
  if Z.of_nat p =? 478 then b478 else
  if Z.of_nat p =? 481 then b481 else
  if Z.of_nat p =? 482 then b482 else
  StqPack.bank p) n.
Lemma cached p n : cache p n = row_at cells p n.
Proof.
  unfold cache. enough (forall p, nth_error (StqPack.bank p) n = row_at cells p n) as T.
  { repeat match goal with
    | |- context[if Z.of_nat p =? ?k then _ else _] =>
      destruct (Z.of_nat p =? k) eqn:?; [replace p with (Z.to_nat k) by
        (match goal with E : (Z.of_nat p =? k) = true |- _ => apply Z.eqb_eq in E;rewrite <- E,Nat2Z.id;reflexivity end);apply T|]
    end. apply T. }
  clear p. intro p. unfold StqPack.bank,row_at. destruct (nth_error cells p) as [s|];[destruct (RV.decode s)|];
    try reflexivity;destruct n;reflexivity.
Qed.
Fixpoint same (x y:RV.expr) : bool := match x,y with
 | VExprPriLiteral l,VExprPriLiteral r => if SqNextCert.eql l r then true else false
 | VExprId i,VExprId j => i =? j
 | VExprPriSelectConstRange a b c,VExprPriSelectConstRange p q r =>
   same a p && same b q && same c r
 | VExprCast a b,VExprCast p q => same a p && same b q
 | VExprBinOp op a b,VExprBinOp op' p q =>
   if SqNextCert.eqop op op' then same a p && same b q else false
 | VExprUniOp VUniNot a,VExprUniOp VUniNot b => same a b
 | VExprCond a b c,VExprCond p q r => same a p && same b q && same c r
 | _,_ => false end.
Lemma sound x y : same x y = true -> x=y.
Proof.
 revert y. induction x;cbn [same]; try discriminate;
 destruct y; try discriminate; cbn [same];
 repeat match goal with
 | |- context[if ?e then _ else _] => destruct e;[subst|discriminate]
 | |- context[match ?op with VUniNot => _ | _ => _ end] => destruct op;try discriminate
 end; rewrite ?andb_true_iff,?Z.eqb_eq;intros;f_equal;intuition.
Qed.
Definition test f p w e :=
 match f (pg p) (ix p) with
 | Some (RV.Eqn k n false None t) => (k =? id p) && (n =? w) && same t (RV.resize w e)
 | _ => false end.
Definition audit f b i :=
 let t := link b i in
 test f (cmp t) 1 (equals 3 (tap_expr 3 (source i 0)) b) &&
 test f (select t) 1 (both (pulse i) (id (cmp t))) &&
 test f (we t) 1 (choose b i (RV.lit 1 1) (previous we b i 1)) &&
 test f (line t) 4 (choose b i (tap_expr 4 (source i 3)) (previous line b i 4)).
Definition row f b l :=
 test f (target b l) 1 (equals 4 (previous line b 8 4) l) &&
 test f (enable b l) 1 (both (id (we (link b 7))) (id (target b l))).
Definition checks f := RobPort.each 8 (fun b =>
  RobPort.each 8 (audit f b) && RobPort.each 16 (row f b)).
Lemma checked : checks cache=true.
Proof. vm_compute. reflexivity. Qed.
End RobBankMap.
