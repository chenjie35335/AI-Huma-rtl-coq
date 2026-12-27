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
From Huma Require Import HumaDutReadZero.

Import ReadZero.

From Huma Require Import HumaDutResultCheck HumaDutShiftCheck.

Module PipelineRetryPins.
Definition p (k a b:Z):=L k (Z.to_nat a) (Z.to_nat b).
Definition key i:=nth (i-14)%nat [(p 177704 804 456);(p 177706 804 474);(p 177708 804 482);(p 177710 814 191);(p 177712 524 337);(p 177714 524 342);(p 177716 160 700)] (p 0 0 0).
Record entry:=E { sel:link; block:link; test:link; cmp:link; lt:link; eq:link }.
Definition table:=[
 [E (p 328324 805 62) (p 177720 805 24) (p 177718 804 469) (p 177719 804 509) (p 177719 804 509) (p 177719 804 509);
  E (p 328323 805 92) (p 177724 805 33) (p 177722 804 477) (p 177723 804 523) (p 177723 804 523) (p 177723 804 523);
  E (p 328322 816 203) (p 177728 815 615) (p 177726 814 184) (p 177727 815 287) (p 177727 815 287) (p 177727 815 287);
  E (p 328321 816 566) (p 177733 805 7) (p 177731 804 419) (p 177732 804 488) (p 177732 804 488) (p 177732 804 488);
  E (p 328320 816 799) (p 177737 805 8) (p 177735 804 420) (p 177736 804 489) (p 177736 804 489) (p 177736 804 489);
  E (p 328319 817 25) (p 177742 805 9) (p 177739 804 421) (p 177741 804 490) (p 177741 804 490) (p 177741 804 490)];
 [E (p 328318 805 93) (p 177753 805 63) (p 177749 804 451) (p 177752 805 25) (p 177750 804 510) (p 177751 804 511);
  E (p 328317 805 117) (p 177758 805 34) (p 177756 804 478) (p 177757 804 524) (p 177757 804 524) (p 177757 804 524);
  E (p 328316 816 204) (p 177762 815 616) (p 177760 814 185) (p 177761 815 288) (p 177761 815 288) (p 177761 815 288);
  E (p 328315 816 567) (p 177767 805 26) (p 177765 804 436) (p 177766 804 512) (p 177766 804 512) (p 177766 804 512);
  E (p 328314 816 800) (p 177771 805 27) (p 177769 804 437) (p 177770 804 513) (p 177770 804 513) (p 177770 804 513);
  E (p 328313 817 26) (p 177775 805 28) (p 177773 804 438) (p 177774 804 514) (p 177774 804 514) (p 177774 804 514)];
 [E (p 328312 805 95) (p 177787 805 68) (p 177783 804 452) (p 177786 805 35) (p 177784 804 525) (p 177785 804 526);
  E (p 328311 805 119) (p 177794 805 69) (p 177790 804 470) (p 177793 805 36) (p 177791 804 527) (p 177792 804 528);
  E (p 328310 816 205) (p 177799 815 617) (p 177796 814 186) (p 177797 815 289) (p 177797 815 289) (p 177797 815 289);
  E (p 328309 816 568) (p 177803 805 37) (p 177801 804 443) (p 177802 804 529) (p 177802 804 529) (p 177802 804 529);
  E (p 328308 816 801) (p 177808 805 38) (p 177806 804 444) (p 177807 804 530) (p 177807 804 530) (p 177807 804 530);
  E (p 328307 817 27) (p 177812 805 39) (p 177810 804 445) (p 177811 804 531) (p 177811 804 531) (p 177811 804 531)];
 [E (p 328303 816 569) (p 177826 816 206) (p 177820 812 693) (p 177823 815 618) (p 177821 815 290) (p 177822 815 291);
  E (p 328302 816 802) (p 177832 816 207) (p 177828 812 694) (p 177831 815 619) (p 177829 815 292) (p 177830 815 293);
  E (p 328301 817 28) (p 177838 816 208) (p 177834 812 695) (p 177837 815 620) (p 177835 815 294) (p 177836 815 295);
  E (p 328300 817 121) (p 177842 815 621) (p 177840 812 696) (p 177841 815 296) (p 177841 815 296) (p 177841 815 296);
  E (p 328299 817 213) (p 177846 815 622) (p 177844 812 697) (p 177845 815 297) (p 177845 815 297) (p 177845 815 297);
  E (p 328298 817 303) (p 177850 815 623) (p 177848 812 698) (p 177849 815 298) (p 177849 815 298) (p 177849 815 298)]].
Definition at_ i n:=nth n (nth (i-14)%nat table []) (E (p 0 0 0) (p 0 0 0) (p 0 0 0) (p 0 0 0) (p 0 0 0) (p 0 0 0)).
Definition other i n:=if Nat.ltb (n+14) i then (n+14)%nat else (n+15)%nat.
Definition side l:=if Nat.ltb l 18 then false else true.
Definition pri i:=join 2 1 (RV.lit 1 (Z.b2z (side i))) (op (key i)).
Definition prior i n:=match n with O=>RV.lit 1 1|S m=>op (sel (at_ i m)) end.
Definition checks f i n:=let a:=at_ i n in let j:=other i n in
 ShiftCheck.widthb f (key i) 1 && ShiftCheck.widthb f (key j) 1 && ShiftCheck.widthb f (test a) 1 &&
 ShiftCheck.drive f (sel a) 1 (VExprCond (op (block a)) (RV.lit 1 0) (prior i n)) &&
 ShiftCheck.drive f (block a) 1 (la (op (test a)) (op (cmp a))) &&
 ShiftCheck.drive f (lt a) 1 (VExprBinOp VBinLt (pri j) (pri i)) &&
 (if Nat.ltb j i then
   ShiftCheck.drive f (eq a) 1 (VExprBinOp VBinEq (pri j) (pri i)) &&
   ShiftCheck.drive f (cmp a) 1 (VExprBinOp VBinLOr (op (lt a)) (op (eq a)))
 else id (cmp a)=?id (lt a)).
Definition mask:=Eval vm_compute in map (fun k=>existsb (Nat.eqb k) [805;804;816;815;814;817;812;524;160]%nat) (seq 0 818).
Lemma cert:let f:=ResultCheck.cache mask in
 forallb (fun i=>forallb (checks f i) (seq 0 6)) (seq 14 4)=true.
Proof. vm_compute;reflexivity. Qed.
End PipelineRetryPins.
