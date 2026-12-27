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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute HumaDutArbKill HumaDivControl.
From Huma Require Import HumaDutExDiv HumaDiv HumaDutArbBus.
From Huma Require Import HumaDivStep HumaDutExDivSign HumaDutStqWrite.
From Huma Require Import HumaDutExDivStep.
From Huma Require Import HumaDutExDivClock.
Module ExDivLoad.
Import ExDiv ExDivSign ExDivStep.
Record operand := Operand { arg:link; sign:link; negative:link; minus:link; absolute:link;
 small:link; mag:link }.
Record issue := Issue { func:link; halfop:link; is_signed:link; left:operand; right:operand;
 half_nz:link; full_nz:link; nz:link; xor_sign:link; neg_quo:link }.
Definition pad (upper:bool) k :=
 if upper then join 32 16 (op k) (RV.lit 16 0)
 else join 32 16 (RV.lit 16 0) (op k).
Definition rows i a b :=
 atwidth (arg a) 32 /\ atwidth (small a) 16 /\
 drives (sign a) 1 (VExprCond (op (halfop i)) (cut (arg a) 32 15 1) (cut (arg a) 32 31 1)) /\
 drives (negative a) 1 (la (op (is_signed i)) (op (sign a))) /\
 drives (minus a) 32 (VExprBinOp VBinSub (RV.lit 32 0) (op (arg a))) /\
 drives (absolute a) 32 (VExprCond (op (negative a)) (op (minus a)) (op (arg a))) /\
 drives (mag a) 32 (VExprCond (op (halfop i)) (pad b (small a)) (op (absolute a))).
Definition valid i :=
 atwidth (func i) 3 /\ atwidth (halfop i) 1 /\
 drives (is_signed i) 1 (not5 (cut (func i) 3 0 1)) /\
 rows i (left i) true /\ rows i (right i) false /\ atwidth (half_nz i) 1 /\
 drives (full_nz i) 1 (VExprUniOp VUniOr (op (arg (right i)))) /\
 drives (nz i) 1 (VExprCond (op (halfop i)) (op (half_nz i)) (op (full_nz i))) /\
 drives (xor_sign i) 1 (VExprBinOp VBinNEq (op (negative (left i))) (op (negative (right i)))) /\
 drives (neg_quo i) 1 (la (op (xor_sign i)) (op (nz i))).
Definition src st a := word st (id (arg a)).
Definition mode st i := negb (StqWrite.cut (word st (id (func i))) 0 1 =? 1).
Definition want_rem st i := StqWrite.cut (word st (id (func i))) 1 1 =? 1.
Definition issue0 := Issue
 (L 236714 849 742)
 (L 236718 849 746)
 (L 56829 7 609)
 (Operand (L 236726 849 754)
 (L 56830 7 607)
 (L 56831 26 36)
 (L 56838 7 602)
 (L 56839 93 134)
 (L 56835 93 133)
 (L 56841 103 1122))
 (Operand (L 236728 849 756)
 (L 56832 7 608)
 (L 56833 26 37)
 (L 56842 7 604)
 (L 56843 93 136)
 (L 56837 93 135)
 (L 56844 103 1123))
 (L 56845 7 605)
 (L 56846 7 606)
 (L 56847 26 35)
 (L 56862 93 137)
 (L 56863 103 1124).
Lemma checked0 : valid issue0.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Definition issue1 := Issue
 (L 236830 849 858)
 (L 236834 849 862)
 (L 56908 7 683)
 (Operand (L 236842 849 870)
 (L 56909 7 681)
 (L 56910 28 34)
 (L 56917 7 676)
 (L 56918 93 204)
 (L 56914 93 203)
 (L 56919 103 1178))
 (Operand (L 236844 849 872)
 (L 56911 7 682)
 (L 56912 28 35)
 (L 56920 7 678)
 (L 56921 93 206)
 (L 56916 93 205)
 (L 56922 103 1179))
 (L 56923 7 679)
 (L 56924 7 680)
 (L 56925 28 33)
 (L 56940 93 207)
 (L 56941 103 1180).
Lemma checked1 : valid issue1.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma read_bit k w i : atwidth k w -> 0<=i<w -> w<2^32 ->
 ev d st (cut k w i 1) = value 1 (Z.b2z (StqWrite.cut (word st (id k)) i 1 =? 1)).
Proof.
 intros T I W. destruct (field _ _ H _ _ i 1 T ltac:(lia) ltac:(lia) ltac:(lia) W) as [L V].
 rewrite V. destruct (bool1 _ L) as [b ->]. destruct b;reflexivity.
Qed.
Lemma operand_ok i a b : atwidth (halfop i) 1 -> B (id (is_signed i)) (mode st i) ->
 rows i a b -> sel st (halfop i)=false ->
 0<=src st a<2^32 /\ B (id (negative a)) (Divider.neg (mode st i) (src st a)) /\
 Select.good d st 32 (op (mag a)) (Divider.mag (mode st i) (src st a)).
Proof.
 intros W G (A & S & M & N & U & V & T) Full.
 pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ A)) as X.
 pose proof (tap_bit _ _ H _ _ _ W) as O. unfold sel in Full. rewrite Full in O.
 pose proof (mux _ _ H _ _ _ 1 _ _ _ _ _ _ M ltac:(lia) O
  (field _ _ H _ _ 15 1 A ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
  (field _ _ H _ _ 31 1 A ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))) as Z0.
 assert (L:B (id (sign a)) (Divider.high <=? src st a)).
 { destruct Z0 as [_ Z0].
   unfold StqWrite.cut in Z0. rewrite bitSlice_alt in Z0 by lia. unfold bitSlice' in Z0.
   replace ((word st (id (arg a)) / 2^31) mod 2^(31+1-31)) with
     (Z.b2z (Divider.high <=? src st a)) in Z0; [exact Z0|].
   unfold Divider.high,src. destruct (_ <=? _) eqn:E.
   - apply Z.leb_le in E. 
     assert (word st (id (arg a))/2^31=1) as -> by
       (symmetry;apply Z.div_unique_pos with (r:=word st (id (arg a))-2^31);lia). reflexivity.
   - apply Z.leb_gt in E. rewrite Z.div_small by lia. reflexivity. }
 assert (Y:B (id (negative a)) (Divider.neg (mode st i) (src st a))) by exact (logical _ _ H _ _ _ _ _ N G L).
 split;[exact X|]. split;[exact Y|].
 pose proof (signed _ _ H _ _ _ _ A (width_of _ _ _ N) U V) as D.
 unfold sel in D. rewrite (ReadRoute.bit_value _ _ _ _ Y) in D.
 change (Select.good d st 32 (op (absolute a)) (Divider.fix_sign
   (Divider.neg (mode st i) (src st a)) (src st a))) in D.
 unfold Divider.fix_sign in D. rewrite (Z.mod_small (src st a) Divider.radix X) in D.
 destruct (PhysicalPc.get _ _ H _ _ _ _ S) as [_ Z1].
 destruct b.
 - exact (mux _ _ H _ _ _ 32 _ _ _ _ _ _ T ltac:(lia) O
    (conj (ArbBus.range _ _ 16 16 ltac:(lia) ltac:(lia))
     (join_value d st 16 16 (op (small a)) (RV.lit 16 0) _ 0 ltac:(lia) ltac:(lia) Z1 eq_refl)) D).
 - exact (mux _ _ H _ _ _ 32 _ _ _ _ _ _ T ltac:(lia) O
    (conj (ArbBus.range _ _ 16 16 ltac:(lia) ltac:(lia))
     (join_value d st 16 16 (RV.lit 16 0) (op (small a)) 0 _ ltac:(lia) ltac:(lia) eq_refl Z1)) D).
Qed.
Lemma decoded i : valid i -> sel st (halfop i)=false ->
 let a:=src st (left i) in let b:=src st (right i) in let s:=mode st i in
 (0<=a<2^32 /\ 0<=b<2^32) /\
 Select.good d st 32 (op (mag (left i))) (Divider.mag s a) /\
 Select.good d st 32 (op (mag (right i))) (Divider.mag s b) /\
 B (id (negative (left i))) (Divider.neg s a) /\
 B (id (neg_quo i)) (xorb (Divider.neg s a) (Divider.neg s b) && negb (b =? 0)).
Proof.
 intros (F & W & S & X & Y & E & N & M & K & T) Full a b s.
 assert (G:B (id (is_signed i)) s).
 { apply (compute _ _ H _ _ _ _ _ _ S). unfold ev,not5,RV.resize,RV.cast. cbn [evalExpr].
   pose proof (read_bit _ _ 0 F ltac:(lia) ltac:(lia)) as U.
   unfold ev in U. rewrite U. unfold s,mode. destruct (_ =? 1);reflexivity. }
 destruct (operand_ok _ _ _ W G X Full) as [A [P V]].
 destruct (operand_ok _ _ _ W G Y Full) as [C [Q L]].
 split;[auto|]. split;[exact V|]. split;[exact L|]. split;[exact P|].
 assert (J:B (id (xor_sign i)) (xorb (Divider.neg s a) (Divider.neg s b))).
 { apply (compute _ _ H _ _ _ _ _ _ K). unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr].
   unfold PhysicalGuard.read in P,Q. rewrite P,Q. fold a b s.
   destruct (Divider.neg s a),(Divider.neg s b);reflexivity. }
 assert (Z0:B (id (full_nz i)) (negb (b=?0))).
 { apply (compute _ _ H _ _ _ _ _ _ N). unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr].
   pose proof (proj2 (PhysicalPc.get _ _ H _ _ _ _ (proj1 Y))) as R.
   unfold rd in R. rewrite R.
   change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (negb (b mod 2^32 =?0))))) =
           value 1 (Z.b2z (negb (b=?0)))).
   rewrite (Z.mod_small b _ C). destruct (b=?0);reflexivity. }
 pose proof (tap_bit _ _ H _ _ _ W) as R. unfold sel in Full. rewrite Full in R.
 assert (Bound:0<=Z.b2z (negb (b=?0))<2^1) by (destruct (b=?0);cbn;lia).
 pose proof (mux _ _ H _ _ _ 1 _ _ _ _ _ _ M ltac:(lia) R
    (PhysicalPc.get _ _ H _ _ _ _ E) (conj Bound Z0)) as Z1.
 exact (logical _ _ H _ _ _ _ _ T J (proj2 Z1)).
Qed.
End Circuit.
End ExDivLoad.
