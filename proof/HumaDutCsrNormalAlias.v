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
From Huma Require Import HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrEvent
  HumaDutCsrSlots0 HumaDutCsrExact HumaDutCsrAlias HumaDutCsrReadonly
  HumaDutCsrWrite HumaDutCsrIrq HumaDutCsrStep HumaDutEdge.
Import CsrRoute PhysicalEvent.
From Huma Require Import HumaDutCsr HumaDutCsrCommands HumaDutLoadCore HumaDutLoadDecode
  HumaDutCsrSlots1 HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4.
Import LoadLogic CsrCommands.
From Huma Require Import HumaDutBankRef HumaDutBankPins HumaDutEdgeRetire.
Import BankRef BankPins CsrWrite.
From Huma Require Import HumaDutBankDut HumaDutCsrPrecise HumaCsrBank HumaCsr.
Import PhysicalCsr.
Local Open Scope Z_scope.
From Huma Require Import HumaDutBankStep HumaDutCsrRead HumaDutCsrPins HumaDutLoadHistory
  HumaDutLoadFetch HumaDutRobFlags HumaDutReadRoute.
From Huma Require HumaEmbed.
From Huma Require Import HumaDutBankRead HumaDutTrapLogic HumaDutTrapAgreement HumaDutTrapPriority
  HumaDutTrapCases HumaDutLdEnable HumaDutInterrupt HumaDutRetire.
From Huma Require Import HumaDutGrant HumaDutTransactions HumaDutPc HumaDutModeDut HumaDutCsrCause.
Import Transactions.
From Huma Require Import HumaDutResult HumaDutResultCheck.
Module CsrNormalAlias.
(* A reference write takes the supervisor or machine masked data.
   Both addresses feed the same Zicsr control path. *)

(* The CSR aliases share the same six command priorities. *)
Local Lemma priority (st:State) (sa ma old:Z) (sup mach:list pin) :
  (    let x0 := if writes st then
      if word st 216475 =? sa then data st (atp sup 0)
      else if word st 216475 =? ma then data st (atp mach 0)
      else word st old else word st old in
    let x1 := if modifies st 8307 then
      if word st 216475 =? sa then data st (atp sup 1)
      else if word st 216475 =? ma then data st (atp mach 1)
      else x0 else x0 in
    let x2 := if modifies st 12403 then
      if word st 216475 =? sa then data st (atp sup 2)
      else if word st 216475 =? ma then data st (atp mach 2)
      else x1 else x1 in
    let x3 := if writes_i st then
      if word st 216475 =? sa then data st (atp sup 3)
      else if word st 216475 =? ma then data st (atp mach 3)
      else x2 else x2 in
    let x4 := if modifies st 24691 then
      if word st 216475 =? sa then data st (atp sup 4)
      else if word st 216475 =? ma then data st (atp mach 4)
      else x3 else x3 in
    let x5 := if clears_i st then
      if word st 216475 =? sa then data st (atp sup 5)
      else if word st 216475 =? ma then data st (atp mach 5)
      else x4 else x4 in
    if flag st 208728 then word st old else if flag st 209125 then x5 else word st old) =
    (if enabled st sa then candidate st sup
  else if enabled st ma then candidate st mach
  else word st old).
Proof.
  unfold enabled,asserted,candidate,LoadDecode.accepted.
  destruct (flag st 208728),(flag st 209125);try reflexivity.
  destruct (word st 216475 =? sa), (word st 216475 =? ma);cbn [andb negb].
  all: destruct (clears_i st);try reflexivity.
  all: destruct (modifies st 24691);try reflexivity.
  all: destruct (writes_i st);try reflexivity.
  all: destruct (modifies st 12403);try reflexivity.
  all: destruct (modifies st 8307);try reflexivity.
  all: destruct (writes st);reflexivity.
Qed.

Record requirement := Q { pin_at:Result.pin; width_at:Z; expr_at:option RV.expr }.
Local Definition valid f t :=
  match expr_at t with
  | None => ResultCheck.atw_b f (pin_at t) (width_at t)
  | Some e => ResultCheck.drives_b f (pin_at t) (width_at t) e
  end.
Local Definition claim t :=
  match expr_at t with
  | None => Result.atw (pin_at t) (width_at t)
  | Some e => Result.drives (pin_at t) (width_at t) e
  end.
Local Lemma sound ps t : valid (ResultCheck.cache ps) t=true -> claim t.
Proof.
  unfold valid,claim. destruct (expr_at t).
  - apply ResultCheck.drives_ok.
  - apply ResultCheck.atw_ok.
Qed.
Local Definition requirements := [
  Q (Result.P 232774 846 808) 32 None;
  Q (Result.P 74555 491 97) 1 (Some (test (node 216475) (RV.lit 12 0x344)));
  Q (Result.P 74560 491 98) 1 (Some (test (node 216475) (RV.lit 12 0x144)));
  Q (Result.P 104581 105 113) 1 None;
  Q (Result.P 90726 431 456) 1 None;
  Q (Result.P 96088 819 719) 1 None;
  Q (Result.P 98697 819 718) 1 None;
  Q (Result.P 208728 160 14) 1 None;
  Q (Result.P 209125 191 81) 1 None;
  Q (Result.P 223308 819 265) 1 None;
  Q (Result.P 223326 819 567) 1 None;
  Q (Result.P 223394 819 568) 1 None;
  Q (Result.P 209402 198 111) 1 (Some (test (RV.lit 32 28787) code_expr));
  Q (Result.P 209404 198 112) 1 (Some (test (RV.lit 32 24691) code_expr));
  Q (Result.P 209413 198 113) 1 (Some (test (RV.lit 32 20595) code_expr));
  Q (Result.P 209426 198 114) 1 (Some (test (RV.lit 32 12403) code_expr));
  Q (Result.P 209427 198 115) 1 (Some (test (RV.lit 32 8307) code_expr));
  Q (Result.P 209438 198 116) 1 (Some (test (RV.lit 32 4211) code_expr));
  Q (Result.P 82252 826 323) 32 None;
  Q (Result.P 82521 826 450) 32 None;
  Q (Result.P 82480 826 578) 32 None;
  Q (Result.P 82429 431 453) 32 None;
  Q (Result.P 82377 820 515) 32 None;
  Q (Result.P 82325 820 504) 32 None;
  Q (Result.P 82541 826 470) 32 None;
  Q (Result.P 82506 826 590) 32 None;
  Q (Result.P 82455 826 708) 32 None;
  Q (Result.P 82404 433 650) 32 None;
  Q (Result.P 82352 820 752) 32 None;
  Q (Result.P 82300 820 742) 32 None;
  Q (Result.P 82554 826 469) 32 (Some (VExprCond (node 74555) (node 82252) (node 232774)));
  Q (Result.P 82567 826 600) 32 (Some (VExprCond (node 74560) (node 82541) (node 82554)));
  Q (Result.P 82580 826 720) 32 (Some (VExprCond (node 223308) (node 82567) (node 232774)));
  Q (Result.P 82593 826 830) 32 (Some (VExprCond (node 96088) (node 82580) (node 232774)));
  Q (Result.P 82606 827 128) 32 (Some (VExprCond (node 209438) (node 82593) (node 232774)));
  Q (Result.P 82619 827 270) 32 (Some (VExprCond (node 74555) (node 82521) (node 82606)));
  Q (Result.P 82632 827 409) 32 (Some (VExprCond (node 74560) (node 82506) (node 82619)));
  Q (Result.P 82645 827 546) 32 (Some (VExprCond (node 223308) (node 82632) (node 82606)));
  Q (Result.P 82658 827 650) 32 (Some (VExprCond (node 90726) (node 82645) (node 82606)));
  Q (Result.P 82671 827 753) 32 (Some (VExprCond (node 98697) (node 82658) (node 82606)));
  Q (Result.P 82684 827 856) 32 (Some (VExprCond (node 209427) (node 82671) (node 82606)));
  Q (Result.P 82697 827 959) 32 (Some (VExprCond (node 74555) (node 82480) (node 82684)));
  Q (Result.P 82710 828 22) 32 (Some (VExprCond (node 74560) (node 82455) (node 82697)));
  Q (Result.P 82723 828 126) 32 (Some (VExprCond (node 223308) (node 82710) (node 82684)));
  Q (Result.P 82736 828 230) 32 (Some (VExprCond (node 90726) (node 82723) (node 82684)));
  Q (Result.P 82749 828 333) 32 (Some (VExprCond (node 98697) (node 82736) (node 82684)));
  Q (Result.P 82762 828 437) 32 (Some (VExprCond (node 209426) (node 82749) (node 82684)));
  Q (Result.P 82765 828 542) 32 (Some (VExprCond (node 74555) (node 82429) (node 82762)));
  Q (Result.P 82770 828 652) 32 (Some (VExprCond (node 74560) (node 82404) (node 82765)));
  Q (Result.P 82785 828 761) 32 (Some (VExprCond (node 223308) (node 82770) (node 82762)));
  Q (Result.P 82802 828 872) 32 (Some (VExprCond (node 223394) (node 82762) (node 82785)));
  Q (Result.P 82815 829 281) 32 (Some (VExprCond (node 209413) (node 82802) (node 82762)));
  Q (Result.P 82829 829 857) 32 (Some (VExprCond (node 74555) (node 82377) (node 82815)));
  Q (Result.P 82842 830 332) 32 (Some (VExprCond (node 74560) (node 82352) (node 82829)));
  Q (Result.P 82855 830 812) 32 (Some (VExprCond (node 223308) (node 82842) (node 82815)));
  Q (Result.P 82868 831 93) 32 (Some (VExprCond (node 90726) (node 82855) (node 82815)));
  Q (Result.P 82881 831 369) 32 (Some (VExprCond (node 98697) (node 82868) (node 82815)));
  Q (Result.P 82895 832 149) 32 (Some (VExprCond (node 209404) (node 82881) (node 82815)));
  Q (Result.P 82908 832 286) 32 (Some (VExprCond (node 74555) (node 82325) (node 82895)));
  Q (Result.P 82921 832 420) 32 (Some (VExprCond (node 74560) (node 82300) (node 82908)));
  Q (Result.P 82934 833 34) 32 (Some (VExprCond (node 223308) (node 82921) (node 82895)));
  Q (Result.P 82956 833 161) 32 (Some (VExprCond (node 90726) (node 82934) (node 82895)));
  Q (Result.P 82973 833 270) 32 (Some (VExprCond (node 223326) (node 82895) (node 82956)));
  Q (Result.P 82986 833 376) 32 (Some (VExprCond (node 209402) (node 82973) (node 82895)));
  Q (Result.P 82999 834 38) 32 (Some (VExprCond (node 209125) (node 82986) (node 232774)));
  Q (Result.P 83010 834 143) 32 (Some (VExprCond (node 104581) (node 82999) (node 232774)));
  Q (Result.P 100545 834 504) 32 (Some (VExprCond (node 208728) (node 232774) (node 83010)));
  Q (Result.P 100545 834 504) 32 None;
  Q (Result.P 232773 846 807) 32 None;
  Q (Result.P 80640 491 101) 1 (Some (test (node 216475) (RV.lit 12 0x304)));
  Q (Result.P 80658 491 102) 1 (Some (test (node 216475) (RV.lit 12 0x104)));
  Q (Result.P 79932 826 318) 32 None;
  Q (Result.P 80199 826 447) 32 None;
  Q (Result.P 80147 826 575) 32 None;
  Q (Result.P 80100 431 450) 32 None;
  Q (Result.P 80060 820 512) 32 None;
  Q (Result.P 80009 820 501) 32 None;
  Q (Result.P 80225 826 465) 32 None;
  Q (Result.P 80174 826 589) 32 None;
  Q (Result.P 80122 826 707) 32 None;
  Q (Result.P 80086 433 649) 32 None;
  Q (Result.P 80035 820 751) 32 None;
  Q (Result.P 79984 820 741) 32 None;
  Q (Result.P 80246 826 464) 32 (Some (VExprCond (node 80640) (node 79932) (node 232773)));
  Q (Result.P 80263 826 596) 32 (Some (VExprCond (node 80658) (node 80225) (node 80246)));
  Q (Result.P 80276 826 716) 32 (Some (VExprCond (node 223308) (node 80263) (node 232773)));
  Q (Result.P 80289 826 826) 32 (Some (VExprCond (node 96088) (node 80276) (node 232773)));
  Q (Result.P 80302 827 124) 32 (Some (VExprCond (node 209438) (node 80289) (node 232773)));
  Q (Result.P 80323 827 266) 32 (Some (VExprCond (node 80640) (node 80199) (node 80302)));
  Q (Result.P 80338 827 405) 32 (Some (VExprCond (node 80658) (node 80174) (node 80323)));
  Q (Result.P 80342 827 542) 32 (Some (VExprCond (node 223308) (node 80338) (node 80302)));
  Q (Result.P 80351 827 646) 32 (Some (VExprCond (node 90726) (node 80342) (node 80302)));
  Q (Result.P 80364 827 749) 32 (Some (VExprCond (node 98697) (node 80351) (node 80302)));
  Q (Result.P 80377 827 852) 32 (Some (VExprCond (node 209427) (node 80364) (node 80302)));
  Q (Result.P 80399 827 955) 32 (Some (VExprCond (node 80640) (node 80147) (node 80377)));
  Q (Result.P 80416 828 18) 32 (Some (VExprCond (node 80658) (node 80122) (node 80399)));
  Q (Result.P 80429 828 122) 32 (Some (VExprCond (node 223308) (node 80416) (node 80377)));
  Q (Result.P 80442 828 226) 32 (Some (VExprCond (node 90726) (node 80429) (node 80377)));
  Q (Result.P 80455 828 329) 32 (Some (VExprCond (node 98697) (node 80442) (node 80377)));
  Q (Result.P 80468 828 433) 32 (Some (VExprCond (node 209426) (node 80455) (node 80377)));
  Q (Result.P 80489 828 538) 32 (Some (VExprCond (node 80640) (node 80100) (node 80468)));
  Q (Result.P 80506 828 648) 32 (Some (VExprCond (node 80658) (node 80086) (node 80489)));
  Q (Result.P 80519 828 757) 32 (Some (VExprCond (node 223308) (node 80506) (node 80468)));
  Q (Result.P 80540 828 868) 32 (Some (VExprCond (node 223394) (node 80468) (node 80519)));
  Q (Result.P 80553 829 277) 32 (Some (VExprCond (node 209413) (node 80540) (node 80468)));
  Q (Result.P 80570 829 853) 32 (Some (VExprCond (node 80640) (node 80060) (node 80553)));
  Q (Result.P 80581 830 328) 32 (Some (VExprCond (node 80658) (node 80035) (node 80570)));
  Q (Result.P 80586 830 808) 32 (Some (VExprCond (node 223308) (node 80581) (node 80553)));
  Q (Result.P 80601 831 89) 32 (Some (VExprCond (node 90726) (node 80586) (node 80553)));
  Q (Result.P 80614 831 365) 32 (Some (VExprCond (node 98697) (node 80601) (node 80553)));
  Q (Result.P 80627 832 145) 32 (Some (VExprCond (node 209404) (node 80614) (node 80553)));
  Q (Result.P 80645 832 283) 32 (Some (VExprCond (node 80640) (node 80009) (node 80627)));
  Q (Result.P 80667 832 417) 32 (Some (VExprCond (node 80658) (node 79984) (node 80645)));
  Q (Result.P 80680 833 31) 32 (Some (VExprCond (node 223308) (node 80667) (node 80627)));
  Q (Result.P 80697 833 159) 32 (Some (VExprCond (node 90726) (node 80680) (node 80627)));
  Q (Result.P 80718 833 269) 32 (Some (VExprCond (node 223326) (node 80627) (node 80697)));
  Q (Result.P 80731 833 375) 32 (Some (VExprCond (node 209402) (node 80718) (node 80627)));
  Q (Result.P 80744 834 37) 32 (Some (VExprCond (node 209125) (node 80731) (node 232773)));
  Q (Result.P 80757 834 142) 32 (Some (VExprCond (node 104581) (node 80744) (node 232773)));
  Q (Result.P 100508 834 503) 32 (Some (VExprCond (node 208728) (node 232773) (node 80757)));
  Q (Result.P 100508 834 503) 32 None].
Local Definition pages := Eval vm_compute in
  let ps := map (fun t=>Result.pg (pin_at t)) requirements in
  let zs := map Z.of_nat ps in
  map (fun n=>existsb (Z.eqb (Z.of_nat n)) zs) (seq 0 (S (fold_right Nat.max O ps))).
Local Lemma cert i : claim (nth i requirements (hd (Q (Result.P 0 0 0) 0 None) requirements)).
Proof.
  assert (E:(let f:=ResultCheck.cache pages in forallb (valid f) requirements)=true)
    by (vm_compute;reflexivity).
  apply (sound pages). cbv zeta in E. rewrite forallb_forall in E. apply E.
  destruct (lt_dec i (List.length requirements)) as [Hi|Hi].
  - now apply nth_In.
  - rewrite nth_overflow by lia. left. reflexivity.
Qed.
Section Circuit.
Variables d st : State.
Hypothesis H : observed d st.
Definition machine37 := [(P 82252 826 323);(P 82521 826 450);(P 82480 826 578);(P 82429 431 453);(P 82377 820 515);(P 82325 820 504)].
Definition supervisor37 := [(P 82541 826 470);(P 82506 826 590);(P 82455 826 708);(P 82404 433 650);(P 82352 820 752);(P 82300 820 742)].
Definition value37 := if enabled st 0x144 then candidate st supervisor37
  else if enabled st 0x344 then candidate st machine37
  else word st 232774.
Lemma reference37 : PhysicalGuard.active st ->
  DutTrace.signal st 100545 32 value37.
Proof.
  intros [Act _].
  pose proof (PhysicalPc.get _ _ H 232774 32 846 808 (cert 0)) as X232774.
  pose proof (BankRef.choose d st H 74555 491 97 0x344 (cert 1) ltac:(lia)) as X74555.
  pose proof (BankRef.choose d st H 74560 491 98 0x144 (cert 2) ltac:(lia)) as X74560.
  assert (X104581 : PhysicalGuard.read d st 104581 true) by
    exact (read_at _ _ H 104581 1 105 113 1 (cert 3) Act).
  pose proof (tap_bit _ _ H 90726 431 456 (cert 4)) as X90726.
  pose proof (tap_bit _ _ H 96088 819 719 (cert 5)) as X96088.
  pose proof (tap_bit _ _ H 98697 819 718 (cert 6)) as X98697.
  pose proof (tap_bit _ _ H 208728 160 14 (cert 7)) as X208728.
  pose proof (tap_bit _ _ H 209125 191 81 (cert 8)) as X209125.
  pose proof (tap_bit _ _ H 223308 819 265 (cert 9)) as X223308.
  pose proof (tap_bit _ _ H 223326 819 567 (cert 10)) as X223326.
  pose proof (tap_bit _ _ H 223394 819 568 (cert 11)) as X223394.
  pose proof (decode_eq _ _ H 209402 198 111 28787 (cert 12) ltac:(lia)) as X209402.
  pose proof (decode_eq _ _ H 209404 198 112 24691 (cert 13) ltac:(lia)) as X209404.
  pose proof (decode_eq _ _ H 209413 198 113 20595 (cert 14) ltac:(lia)) as X209413.
  pose proof (decode_eq _ _ H 209426 198 114 12403 (cert 15) ltac:(lia)) as X209426.
  pose proof (decode_eq _ _ H 209427 198 115 8307 (cert 16) ltac:(lia)) as X209427.
  pose proof (decode_eq _ _ H 209438 198 116 4211 (cert 17) ltac:(lia)) as X209438.
  pose proof (PhysicalPc.get _ _ H 82252 32 826 323 (cert 18)) as X82252.
  pose proof (PhysicalPc.get _ _ H 82521 32 826 450 (cert 19)) as X82521.
  pose proof (PhysicalPc.get _ _ H 82480 32 826 578 (cert 20)) as X82480.
  pose proof (PhysicalPc.get _ _ H 82429 32 431 453 (cert 21)) as X82429.
  pose proof (PhysicalPc.get _ _ H 82377 32 820 515 (cert 22)) as X82377.
  pose proof (PhysicalPc.get _ _ H 82325 32 820 504 (cert 23)) as X82325.
  pose proof (PhysicalPc.get _ _ H 82541 32 826 470 (cert 24)) as X82541.
  pose proof (PhysicalPc.get _ _ H 82506 32 826 590 (cert 25)) as X82506.
  pose proof (PhysicalPc.get _ _ H 82455 32 826 708 (cert 26)) as X82455.
  pose proof (PhysicalPc.get _ _ H 82404 32 433 650 (cert 27)) as X82404.
  pose proof (PhysicalPc.get _ _ H 82352 32 820 752 (cert 28)) as X82352.
  pose proof (PhysicalPc.get _ _ H 82300 32 820 742 (cert 29)) as X82300.
  pose proof (mux32 d st H 826 469 82554 74555 (node 82252) (node 232774) _ _ _
    (cert 30) X74555 X82252 X232774) as X82554.
  pose proof (mux32 d st H 826 600 82567 74560 (node 82541) (node 82554) _ _ _
    (cert 31) X74560 X82541 X82554) as X82567.
  pose proof (mux32 d st H 826 720 82580 223308 (node 82567) (node 232774) _ _ _
    (cert 32) X223308 X82567 X232774) as X82580.
  pose proof (mux32 d st H 826 830 82593 96088 (node 82580) (node 232774) _ _ _
    (cert 33) X96088 X82580 X232774) as X82593.
  pose proof (mux32 d st H 827 128 82606 209438 (node 82593) (node 232774) _ _ _
    (cert 34) X209438 X82593 X232774) as X82606.
  rewrite combine2 in X82606.
  pose proof (mux32 d st H 827 270 82619 74555 (node 82521) (node 82606) _ _ _
    (cert 35) X74555 X82521 X82606) as X82619.
  pose proof (mux32 d st H 827 409 82632 74560 (node 82506) (node 82619) _ _ _
    (cert 36) X74560 X82506 X82619) as X82632.
  pose proof (mux32 d st H 827 546 82645 223308 (node 82632) (node 82606) _ _ _
    (cert 37) X223308 X82632 X82606) as X82645.
  pose proof (mux32 d st H 827 650 82658 90726 (node 82645) (node 82606) _ _ _
    (cert 38) X90726 X82645 X82606) as X82658.
  pose proof (mux32 d st H 827 753 82671 98697 (node 82658) (node 82606) _ _ _
    (cert 39) X98697 X82658 X82606) as X82671.
  pose proof (mux32 d st H 827 856 82684 209427 (node 82671) (node 82606) _ _ _
    (cert 40) X209427 X82671 X82606) as X82684.
  rewrite combine3 in X82684.
  pose proof (mux32 d st H 827 959 82697 74555 (node 82480) (node 82684) _ _ _
    (cert 41) X74555 X82480 X82684) as X82697.
  pose proof (mux32 d st H 828 22 82710 74560 (node 82455) (node 82697) _ _ _
    (cert 42) X74560 X82455 X82697) as X82710.
  pose proof (mux32 d st H 828 126 82723 223308 (node 82710) (node 82684) _ _ _
    (cert 43) X223308 X82710 X82684) as X82723.
  pose proof (mux32 d st H 828 230 82736 90726 (node 82723) (node 82684) _ _ _
    (cert 44) X90726 X82723 X82684) as X82736.
  pose proof (mux32 d st H 828 333 82749 98697 (node 82736) (node 82684) _ _ _
    (cert 45) X98697 X82736 X82684) as X82749.
  pose proof (mux32 d st H 828 437 82762 209426 (node 82749) (node 82684) _ _ _
    (cert 46) X209426 X82749 X82684) as X82762.
  rewrite combine3 in X82762.
  pose proof (mux32 d st H 828 542 82765 74555 (node 82429) (node 82762) _ _ _
    (cert 47) X74555 X82429 X82762) as X82765.
  pose proof (mux32 d st H 828 652 82770 74560 (node 82404) (node 82765) _ _ _
    (cert 48) X74560 X82404 X82765) as X82770.
  pose proof (mux32 d st H 828 761 82785 223308 (node 82770) (node 82762) _ _ _
    (cert 49) X223308 X82770 X82762) as X82785.
  pose proof (mux32 d st H 828 872 82802 223394 (node 82762) (node 82785) _ _ _
    (cert 50) X223394 X82762 X82785) as X82802.
  pose proof (mux32 d st H 829 281 82815 209413 (node 82802) (node 82762) _ _ _
    (cert 51) X209413 X82802 X82762) as X82815.
  rewrite alternate2 in X82815.
  pose proof (mux32 d st H 829 857 82829 74555 (node 82377) (node 82815) _ _ _
    (cert 52) X74555 X82377 X82815) as X82829.
  pose proof (mux32 d st H 830 332 82842 74560 (node 82352) (node 82829) _ _ _
    (cert 53) X74560 X82352 X82829) as X82842.
  pose proof (mux32 d st H 830 812 82855 223308 (node 82842) (node 82815) _ _ _
    (cert 54) X223308 X82842 X82815) as X82855.
  pose proof (mux32 d st H 831 93 82868 90726 (node 82855) (node 82815) _ _ _
    (cert 55) X90726 X82855 X82815) as X82868.
  pose proof (mux32 d st H 831 369 82881 98697 (node 82868) (node 82815) _ _ _
    (cert 56) X98697 X82868 X82815) as X82881.
  pose proof (mux32 d st H 832 149 82895 209404 (node 82881) (node 82815) _ _ _
    (cert 57) X209404 X82881 X82815) as X82895.
  rewrite combine3 in X82895.
  pose proof (mux32 d st H 832 286 82908 74555 (node 82325) (node 82895) _ _ _
    (cert 58) X74555 X82325 X82895) as X82908.
  pose proof (mux32 d st H 832 420 82921 74560 (node 82300) (node 82908) _ _ _
    (cert 59) X74560 X82300 X82908) as X82921.
  pose proof (mux32 d st H 833 34 82934 223308 (node 82921) (node 82895) _ _ _
    (cert 60) X223308 X82921 X82895) as X82934.
  pose proof (mux32 d st H 833 161 82956 90726 (node 82934) (node 82895) _ _ _
    (cert 61) X90726 X82934 X82895) as X82956.
  pose proof (mux32 d st H 833 270 82973 223326 (node 82895) (node 82956) _ _ _
    (cert 62) X223326 X82895 X82956) as X82973.
  pose proof (mux32 d st H 833 376 82986 209402 (node 82973) (node 82895) _ _ _
    (cert 63) X209402 X82973 X82895) as X82986.
  rewrite alternate3 in X82986.
  pose proof (mux32 d st H 834 38 82999 209125 (node 82986) (node 232774) _ _ _
    (cert 64) X209125 X82986 X232774) as X82999.
  pose proof (mux32 d st H 834 143 83010 104581 (node 82999) (node 232774) _ _ _
    (cert 65) X104581 X82999 X232774) as X83010.
  pose proof (mux32 d st H 834 504 100545 208728 (node 232774) (node 83010) _ _ _
    (cert 66) X208728 X232774 X83010) as X100545.
  change (good d st 32 (node 100545) (
    let x0 := if writes st then
      if word st 216475 =? 0x144 then data st (atp supervisor37 0)
      else if word st 216475 =? 0x344 then data st (atp machine37 0)
      else word st 232774 else word st 232774 in
    let x1 := if modifies st 8307 then
      if word st 216475 =? 0x144 then data st (atp supervisor37 1)
      else if word st 216475 =? 0x344 then data st (atp machine37 1)
      else x0 else x0 in
    let x2 := if modifies st 12403 then
      if word st 216475 =? 0x144 then data st (atp supervisor37 2)
      else if word st 216475 =? 0x344 then data st (atp machine37 2)
      else x1 else x1 in
    let x3 := if writes_i st then
      if word st 216475 =? 0x144 then data st (atp supervisor37 3)
      else if word st 216475 =? 0x344 then data st (atp machine37 3)
      else x2 else x2 in
    let x4 := if modifies st 24691 then
      if word st 216475 =? 0x144 then data st (atp supervisor37 4)
      else if word st 216475 =? 0x344 then data st (atp machine37 4)
      else x3 else x3 in
    let x5 := if clears_i st then
      if word st 216475 =? 0x144 then data st (atp supervisor37 5)
      else if word st 216475 =? 0x344 then data st (atp machine37 5)
      else x4 else x4 in
    if flag st 208728 then word st 232774 else if flag st 209125 then x5 else word st 232774)) in X100545.
  rewrite priority in X100545.
  pose proof (X100545 : good d st 32 (node 100545) value37) as R.
  split;[exact (proj1 R)|]. rewrite <- (proj1 (typed _ _ H 834 504 100545 32 (cert 67))).
  exact (proj2 R).
Qed.
Definition machine38 := [(P 79932 826 318);(P 80199 826 447);(P 80147 826 575);(P 80100 431 450);(P 80060 820 512);(P 80009 820 501)].
Definition supervisor38 := [(P 80225 826 465);(P 80174 826 589);(P 80122 826 707);(P 80086 433 649);(P 80035 820 751);(P 79984 820 741)].
Definition value38 := if enabled st 0x104 then candidate st supervisor38
  else if enabled st 0x304 then candidate st machine38
  else word st 232773.
Lemma reference38 : PhysicalGuard.active st ->
  DutTrace.signal st 100508 32 value38.
Proof.
  intros [Act _].
  pose proof (PhysicalPc.get _ _ H 232773 32 846 807 (cert 68)) as X232773.
  pose proof (BankRef.choose d st H 80640 491 101 0x304 (cert 69) ltac:(lia)) as X80640.
  pose proof (BankRef.choose d st H 80658 491 102 0x104 (cert 70) ltac:(lia)) as X80658.
  assert (X104581 : PhysicalGuard.read d st 104581 true) by
    exact (read_at _ _ H 104581 1 105 113 1 (cert 3) Act).
  pose proof (tap_bit _ _ H 90726 431 456 (cert 4)) as X90726.
  pose proof (tap_bit _ _ H 96088 819 719 (cert 5)) as X96088.
  pose proof (tap_bit _ _ H 98697 819 718 (cert 6)) as X98697.
  pose proof (tap_bit _ _ H 208728 160 14 (cert 7)) as X208728.
  pose proof (tap_bit _ _ H 209125 191 81 (cert 8)) as X209125.
  pose proof (tap_bit _ _ H 223308 819 265 (cert 9)) as X223308.
  pose proof (tap_bit _ _ H 223326 819 567 (cert 10)) as X223326.
  pose proof (tap_bit _ _ H 223394 819 568 (cert 11)) as X223394.
  pose proof (decode_eq _ _ H 209402 198 111 28787 (cert 12) ltac:(lia)) as X209402.
  pose proof (decode_eq _ _ H 209404 198 112 24691 (cert 13) ltac:(lia)) as X209404.
  pose proof (decode_eq _ _ H 209413 198 113 20595 (cert 14) ltac:(lia)) as X209413.
  pose proof (decode_eq _ _ H 209426 198 114 12403 (cert 15) ltac:(lia)) as X209426.
  pose proof (decode_eq _ _ H 209427 198 115 8307 (cert 16) ltac:(lia)) as X209427.
  pose proof (decode_eq _ _ H 209438 198 116 4211 (cert 17) ltac:(lia)) as X209438.
  pose proof (PhysicalPc.get _ _ H 79932 32 826 318 (cert 71)) as X79932.
  pose proof (PhysicalPc.get _ _ H 80199 32 826 447 (cert 72)) as X80199.
  pose proof (PhysicalPc.get _ _ H 80147 32 826 575 (cert 73)) as X80147.
  pose proof (PhysicalPc.get _ _ H 80100 32 431 450 (cert 74)) as X80100.
  pose proof (PhysicalPc.get _ _ H 80060 32 820 512 (cert 75)) as X80060.
  pose proof (PhysicalPc.get _ _ H 80009 32 820 501 (cert 76)) as X80009.
  pose proof (PhysicalPc.get _ _ H 80225 32 826 465 (cert 77)) as X80225.
  pose proof (PhysicalPc.get _ _ H 80174 32 826 589 (cert 78)) as X80174.
  pose proof (PhysicalPc.get _ _ H 80122 32 826 707 (cert 79)) as X80122.
  pose proof (PhysicalPc.get _ _ H 80086 32 433 649 (cert 80)) as X80086.
  pose proof (PhysicalPc.get _ _ H 80035 32 820 751 (cert 81)) as X80035.
  pose proof (PhysicalPc.get _ _ H 79984 32 820 741 (cert 82)) as X79984.
  pose proof (mux32 d st H 826 464 80246 80640 (node 79932) (node 232773) _ _ _
    (cert 83) X80640 X79932 X232773) as X80246.
  pose proof (mux32 d st H 826 596 80263 80658 (node 80225) (node 80246) _ _ _
    (cert 84) X80658 X80225 X80246) as X80263.
  pose proof (mux32 d st H 826 716 80276 223308 (node 80263) (node 232773) _ _ _
    (cert 85) X223308 X80263 X232773) as X80276.
  pose proof (mux32 d st H 826 826 80289 96088 (node 80276) (node 232773) _ _ _
    (cert 86) X96088 X80276 X232773) as X80289.
  pose proof (mux32 d st H 827 124 80302 209438 (node 80289) (node 232773) _ _ _
    (cert 87) X209438 X80289 X232773) as X80302.
  rewrite combine2 in X80302.
  pose proof (mux32 d st H 827 266 80323 80640 (node 80199) (node 80302) _ _ _
    (cert 88) X80640 X80199 X80302) as X80323.
  pose proof (mux32 d st H 827 405 80338 80658 (node 80174) (node 80323) _ _ _
    (cert 89) X80658 X80174 X80323) as X80338.
  pose proof (mux32 d st H 827 542 80342 223308 (node 80338) (node 80302) _ _ _
    (cert 90) X223308 X80338 X80302) as X80342.
  pose proof (mux32 d st H 827 646 80351 90726 (node 80342) (node 80302) _ _ _
    (cert 91) X90726 X80342 X80302) as X80351.
  pose proof (mux32 d st H 827 749 80364 98697 (node 80351) (node 80302) _ _ _
    (cert 92) X98697 X80351 X80302) as X80364.
  pose proof (mux32 d st H 827 852 80377 209427 (node 80364) (node 80302) _ _ _
    (cert 93) X209427 X80364 X80302) as X80377.
  rewrite combine3 in X80377.
  pose proof (mux32 d st H 827 955 80399 80640 (node 80147) (node 80377) _ _ _
    (cert 94) X80640 X80147 X80377) as X80399.
  pose proof (mux32 d st H 828 18 80416 80658 (node 80122) (node 80399) _ _ _
    (cert 95) X80658 X80122 X80399) as X80416.
  pose proof (mux32 d st H 828 122 80429 223308 (node 80416) (node 80377) _ _ _
    (cert 96) X223308 X80416 X80377) as X80429.
  pose proof (mux32 d st H 828 226 80442 90726 (node 80429) (node 80377) _ _ _
    (cert 97) X90726 X80429 X80377) as X80442.
  pose proof (mux32 d st H 828 329 80455 98697 (node 80442) (node 80377) _ _ _
    (cert 98) X98697 X80442 X80377) as X80455.
  pose proof (mux32 d st H 828 433 80468 209426 (node 80455) (node 80377) _ _ _
    (cert 99) X209426 X80455 X80377) as X80468.
  rewrite combine3 in X80468.
  pose proof (mux32 d st H 828 538 80489 80640 (node 80100) (node 80468) _ _ _
    (cert 100) X80640 X80100 X80468) as X80489.
  pose proof (mux32 d st H 828 648 80506 80658 (node 80086) (node 80489) _ _ _
    (cert 101) X80658 X80086 X80489) as X80506.
  pose proof (mux32 d st H 828 757 80519 223308 (node 80506) (node 80468) _ _ _
    (cert 102) X223308 X80506 X80468) as X80519.
  pose proof (mux32 d st H 828 868 80540 223394 (node 80468) (node 80519) _ _ _
    (cert 103) X223394 X80468 X80519) as X80540.
  pose proof (mux32 d st H 829 277 80553 209413 (node 80540) (node 80468) _ _ _
    (cert 104) X209413 X80540 X80468) as X80553.
  rewrite alternate2 in X80553.
  pose proof (mux32 d st H 829 853 80570 80640 (node 80060) (node 80553) _ _ _
    (cert 105) X80640 X80060 X80553) as X80570.
  pose proof (mux32 d st H 830 328 80581 80658 (node 80035) (node 80570) _ _ _
    (cert 106) X80658 X80035 X80570) as X80581.
  pose proof (mux32 d st H 830 808 80586 223308 (node 80581) (node 80553) _ _ _
    (cert 107) X223308 X80581 X80553) as X80586.
  pose proof (mux32 d st H 831 89 80601 90726 (node 80586) (node 80553) _ _ _
    (cert 108) X90726 X80586 X80553) as X80601.
  pose proof (mux32 d st H 831 365 80614 98697 (node 80601) (node 80553) _ _ _
    (cert 109) X98697 X80601 X80553) as X80614.
  pose proof (mux32 d st H 832 145 80627 209404 (node 80614) (node 80553) _ _ _
    (cert 110) X209404 X80614 X80553) as X80627.
  rewrite combine3 in X80627.
  pose proof (mux32 d st H 832 283 80645 80640 (node 80009) (node 80627) _ _ _
    (cert 111) X80640 X80009 X80627) as X80645.
  pose proof (mux32 d st H 832 417 80667 80658 (node 79984) (node 80645) _ _ _
    (cert 112) X80658 X79984 X80645) as X80667.
  pose proof (mux32 d st H 833 31 80680 223308 (node 80667) (node 80627) _ _ _
    (cert 113) X223308 X80667 X80627) as X80680.
  pose proof (mux32 d st H 833 159 80697 90726 (node 80680) (node 80627) _ _ _
    (cert 114) X90726 X80680 X80627) as X80697.
  pose proof (mux32 d st H 833 269 80718 223326 (node 80627) (node 80697) _ _ _
    (cert 115) X223326 X80627 X80697) as X80718.
  pose proof (mux32 d st H 833 375 80731 209402 (node 80718) (node 80627) _ _ _
    (cert 116) X209402 X80718 X80627) as X80731.
  rewrite alternate3 in X80731.
  pose proof (mux32 d st H 834 37 80744 209125 (node 80731) (node 232773) _ _ _
    (cert 117) X209125 X80731 X232773) as X80744.
  pose proof (mux32 d st H 834 142 80757 104581 (node 80744) (node 232773) _ _ _
    (cert 118) X104581 X80744 X232773) as X80757.
  pose proof (mux32 d st H 834 503 100508 208728 (node 232773) (node 80757) _ _ _
    (cert 119) X208728 X232773 X80757) as X100508.
  change (good d st 32 (node 100508) (
    let x0 := if writes st then
      if word st 216475 =? 0x104 then data st (atp supervisor38 0)
      else if word st 216475 =? 0x304 then data st (atp machine38 0)
      else word st 232773 else word st 232773 in
    let x1 := if modifies st 8307 then
      if word st 216475 =? 0x104 then data st (atp supervisor38 1)
      else if word st 216475 =? 0x304 then data st (atp machine38 1)
      else x0 else x0 in
    let x2 := if modifies st 12403 then
      if word st 216475 =? 0x104 then data st (atp supervisor38 2)
      else if word st 216475 =? 0x304 then data st (atp machine38 2)
      else x1 else x1 in
    let x3 := if writes_i st then
      if word st 216475 =? 0x104 then data st (atp supervisor38 3)
      else if word st 216475 =? 0x304 then data st (atp machine38 3)
      else x2 else x2 in
    let x4 := if modifies st 24691 then
      if word st 216475 =? 0x104 then data st (atp supervisor38 4)
      else if word st 216475 =? 0x304 then data st (atp machine38 4)
      else x3 else x3 in
    let x5 := if clears_i st then
      if word st 216475 =? 0x104 then data st (atp supervisor38 5)
      else if word st 216475 =? 0x304 then data st (atp machine38 5)
      else x4 else x4 in
    if flag st 208728 then word st 232773 else if flag st 209125 then x5 else word st 232773)) in X100508.
  rewrite priority in X100508.
  pose proof (X100508 : good d st 32 (node 100508) value38) as R.
  split;[exact (proj1 R)|]. rewrite <- (proj1 (typed _ _ H 834 503 100508 32 (cert 120))).
  exact (proj2 R).
Qed.
End Circuit.
End CsrNormalAlias.
