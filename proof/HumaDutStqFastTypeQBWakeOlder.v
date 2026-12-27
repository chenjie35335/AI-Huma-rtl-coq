From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutStqFastTypeQBDReady.

Import ReadZero StqFastTypeQBDReady.
From Huma Require Import HumaDutBus HumaDutGuard.
Import Bus.
From Huma Require Import HumaDutStore.
Import NativeStore.

From Huma Require Import HumaDutStqFastTypeQBWakeDemand.
From Huma Require HumaDutResultCheck HumaDutResult.
Module StqFastTypeQBWakeOlder.
Import StqFastTypeQBWakeDemand.
Inductive tree:=Leaf (k cmp:link) (n:nat) | Merge (k:link) (l r:tree).
Definition dest m:=nth m [(L 222644 102 776);(L 222651 103 14);(L 222657 103 47);(L 222664 103 77);(L 222670 103 104);(L 222677 103 128);(L 222684 103 149)] z.
Definition dst m:=nth m [(L 235505 848 864);(L 235540 848 899);(L 235575 848 934);(L 235610 848 969);(L 235645 848 1004);(L 235680 848 1039);(L 235715 848 1074)] z.
Definition forest:=[Leaf z z 0;
(Leaf (L 222706 107 166) (L 222705 2 600) 0);
(Merge (L 222739 114 8) (Leaf (L 222730 107 169) (L 222728 2 819) 0) (Leaf (L 222737 107 245) (L 222736 2 820) 1));
(Merge (L 222781 117 624) (Merge (L 222772 114 11) (Leaf (L 222763 107 172) (L 222762 2 1044) 0) (Leaf (L 222771 107 248) (L 222770 2 1045) 1)) (Leaf (L 222780 107 279) (L 222779 2 1046) 2));
(Merge (L 222836 120 360) (Merge (L 222826 117 627) (Merge (L 222816 114 14) (Leaf (L 222807 107 175) (L 222806 2 1275) 0) (Leaf (L 222815 107 251) (L 222814 2 1276) 1)) (Leaf (L 222825 107 282) (L 222824 2 1277) 2)) (Leaf (L 222835 107 310) (L 222833 2 1278) 3));
(Merge (L 222899 123 652) (Merge (L 222889 120 363) (Merge (L 222879 117 630) (Merge (L 222869 114 17) (Leaf (L 222860 107 178) (L 222859 3 112) 0) (Leaf (L 222868 107 254) (L 222867 3 113) 1)) (Leaf (L 222878 107 285) (L 222877 3 114) 2)) (Leaf (L 222888 107 313) (L 222887 3 115) 3)) (Leaf (L 222898 107 338) (L 222897 3 116) 4));
(Merge (L 222973 129 106) (Merge (L 222963 123 655) (Merge (L 222954 120 366) (Merge (L 222944 117 633) (Merge (L 222934 114 20) (Leaf (L 222925 107 181) (L 222924 3 355) 0) (Leaf (L 222933 107 257) (L 222932 3 356) 1)) (Leaf (L 222943 107 288) (L 222941 3 357) 2)) (Leaf (L 222952 107 316) (L 222951 3 358) 3)) (Leaf (L 222962 107 341) (L 222961 3 359) 4)) (Leaf (L 222972 107 363) (L 222971 3 360) 5));
(Merge (L 223057 130 540) (Merge (L 223047 129 109) (Merge (L 223037 123 658) (Merge (L 223027 120 369) (Merge (L 223017 117 636) (Merge (L 223007 114 23) (Leaf (L 222998 107 184) (L 222997 3 602) 0) (Leaf (L 223006 107 260) (L 223005 3 603) 1)) (Leaf (L 223016 107 291) (L 223015 3 604) 2)) (Leaf (L 223026 107 319) (L 223025 3 605) 3)) (Leaf (L 223036 107 344) (L 223035 3 606) 4)) (Leaf (L 223046 107 366) (L 223044 3 607) 5)) (Leaf (L 223055 107 385) (L 223054 3 608) 6))].
Definition row b:=nth b forest (Leaf z z 0).
Definition root x:=match x with Leaf k _ _ | Merge k _ _=>k end.
Fixpoint wired a x:=match x with
| Leaf k cmp n=>atwidth (dest n) 1 /\ atwidth (dst n) 7 /\
  drives cmp 1 (VExprBinOp VBinEq (op a) (op (dst n))) /\
  drives k 1 (la (op (dest n)) (op cmp))
| Merge k l r=>drives k 1 (VExprBinOp VBinLOr (op (root l)) (op (root r))) /\ wired a l /\ wired a r
end.
Fixpoint has x m:=match x with Leaf _ _ n=>Nat.eqb n m | Merge _ l r=>has l m || has r m end.
Local Definition port l:=HumaDutResult.Result.P (id l) (ReadZero.page l) (idx l).
Local Fixpoint test f a x:=match x with
| Leaf k cmp n=>HumaDutResultCheck.ResultCheck.atw_b f (port (dest n)) 1 &&
  HumaDutResultCheck.ResultCheck.atw_b f (port (dst n)) 7 &&
  HumaDutResultCheck.ResultCheck.drives_b f (port cmp) 1 (VExprBinOp VBinEq (op a) (op (dst n))) &&
  HumaDutResultCheck.ResultCheck.drives_b f (port k) 1 (la (op (dest n)) (op cmp))
| Merge k l r=>HumaDutResultCheck.ResultCheck.drives_b f (port k) 1 (VExprBinOp VBinLOr (op (root l)) (op (root r))) && test f a l && test f a r
end.
Local Lemma sound m a x:test (HumaDutResultCheck.ResultCheck.cache m) a x=true -> wired a x.
Proof.
 induction x as [k c n|k l IH r JH];cbn [wired test];rewrite !andb_true_iff.
 - intros [[[D E] C] K]. exact (conj (HumaDutResultCheck.ResultCheck.atw_ok _ _ _ D) (conj (HumaDutResultCheck.ResultCheck.atw_ok _ _ _ E)
  (conj (HumaDutResultCheck.ResultCheck.drives_ok _ _ _ _ C) (HumaDutResultCheck.ResultCheck.drives_ok _ _ _ _ K)))).
 - intros [[K L] R]. exact (conj (HumaDutResultCheck.ResultCheck.drives_ok _ _ _ _ K) (conj (IH L) (JH R))).
Qed.
Local Definition mask := Eval vm_compute in map (fun n => existsb (Nat.eqb n) [2;3;102;103;107;114;117;120;123;129;130;848]%nat) (seq 0 851).
Local Lemma certificate : let f:=HumaDutResultCheck.ResultCheck.cache mask in
 forallb (fun b=>test f (key_ (entry b)) (row b)) (seq 1 7)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma checked b : (0<b<8)%nat -> wired (key_ (entry b)) (row b) /\ raw (entry b)=Some (root (row b)).
Proof.
 intro B. split.
 - apply (sound mask). pose proof certificate as C. cbv zeta in C.
   rewrite forallb_forall in C. apply C. apply in_seq. lia.
 - do 8 (destruct b;[first [reflexivity|lia]|]);lia.
Qed.
Lemma included b m : (m<b<8)%nat -> has (row b) m=true.
Proof. intro I. do 8 (destruct b;[do 7 (destruct m;[first [reflexivity|lia]|]);lia|]);lia. Qed.
Lemma sized a x : wired a x -> atwidth (root x) 1.
Proof. destruct x;cbn;[intros (_&_&_&D)|intros (D&_)];exact (width_of _ _ _ D). Qed.
Lemma same d st a b c :
 observed d st -> atwidth a 7 -> atwidth b 7 ->
 drives c 1 (VExprBinOp VBinEq (op a) (op b)) ->
 word st (id a)=word st (id b) -> PhysicalGuard.read d st (id c) true.
Proof.
 intros H A B C E.
 apply (compute _ _ H _ _ _ _ _ _ C).
 destruct (PhysicalPc.get _ _ H _ _ _ _ A) as [_ X].
 destruct (PhysicalPc.get _ _ H _ _ _ _ B) as [_ Y].
 unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr sfbits]. unfold rd in X,Y. rewrite X,Y,E.
 set (v:=word st (id b)).
 change (value 1 (Z.land ((Z.b2z ((v mod 2^7 =? v mod 2^7)) mod 2) mod 2) 1)=value 1 1).
 now rewrite Z.eqb_refl.
Qed.
End StqFastTypeQBWakeOlder.
