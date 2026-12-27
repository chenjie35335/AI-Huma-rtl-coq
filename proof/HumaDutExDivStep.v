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
Module ExDivStep.
Import ExDiv ExDivSign.
Definition cut k w i n := tap_expr n (t k w i).
Record iter := Iter { fit:link; diff:link; rem:link }.
Definition shift x q i := join 33 1 (op x) (cut q 32 i 1).
Definition wide y := join 33 32 (RV.lit 1 0) (op y).
Definition rows x q y i it :=
 atwidth x 32 /\ atwidth q 32 /\ atwidth y 32 /\ 0<=i<32 /\
 drives (fit it) 1 (VExprBinOp VBinGe (shift x q i) (wide y)) /\
 drives (diff it) 33 (VExprBinOp VBinSub (shift x q i) (wide y)) /\
 drives (rem it) 32 (VExprCond (op (fit it)) (cut (diff it) 33 0 32)
   (join 32 1 (cut x 32 0 31) (cut q 32 i 1))).
Definition pushed st q i := StqWrite.cut (word st (id q)) i 1.
Definition h st x q i := 2*word st (id x) + pushed st q i.
Definition fits st x q y i := word st (id y) <=? h st x q i.
Definition residual st x q y i :=
 (h st x q i - word st (id y) * Z.b2z (fits st x q y i)) mod 2^32.
Lemma pair1 z b n : 0<=z<2^n -> 0<=b<2 -> parts z b n 1 = 2*z+b.
Proof.
 intros Z0 B. unfold parts. rewrite (Z.mod_small _ _ Z0),(Z.mod_small b (2^1) B).
 rewrite Z.shiftl_mul_pow2 by lia. assert (b=0 \/ b=1) as [->| ->] by lia;
   replace (z*2^1) with (2*z) by lia;destruct z;try lia;reflexivity.
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma field k w i n : atwidth k w -> 0 < n -> 0 <= i -> i+n <= w -> w < 2^32 ->
 Select.good d st n (cut k w i n) (StqWrite.cut (word st (id k)) i n).
Proof.
 intros K N I U W. apply (good_tap _ _ H n (t k w i) N).
 split;[exact K|]. change (0<=i /\ i+n<=w /\ w<2^32). auto.
Qed.
Lemma stages x q y i it : rows x q y i it ->
 PhysicalGuard.read d st (id (fit it)) (fits st x q y i) /\
 word st (id (rem it)) = residual st x q y i.
Proof.
 intros (X & Q & Y & I & F & D & R).
 destruct (PhysicalPc.get _ _ H _ _ _ _ X) as [A P].
 destruct (PhysicalPc.get _ _ H _ _ _ _ Y) as [B S].
 destruct (field q 32 i 1 Q ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [C T].
 fold (pushed st q i) in C,T.
 pose proof (join_value d st 32 1 (op x) _ _ _ ltac:(lia) ltac:(lia) P T) as J.
 rewrite (pair1 _ _ _ A C) in J.
 change (ev d st (shift x q i)=value 33 (h st x q i)) in J.
 pose proof (join_value d st 1 32 (RV.lit 1 0) (op y) 0 _ ltac:(lia) ltac:(lia) eq_refl S) as K.
 replace (parts 0 (word st (id y)) 1 32) with (word st (id y)) in K
   by (unfold parts;rewrite (Z.mod_small _ _ B);reflexivity).
 change (ev d st (wide y)=value 33 (word st (id y))) in K.
 set (u:=h st x q i) in *. set (v:=word st (id y)) in *.
 assert (U:0<=u<2^33) by (unfold u,h;lia).
 assert (G:PhysicalGuard.read d st (id (fit it)) (v<=?u)).
 { apply (compute _ _ H _ _ _ _ _ _ F). unfold ev,RV.resize,RV.cast. cbn [evalExpr].
   unfold ev in J,K. rewrite J,K.
   change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z ((u mod 2^33) >=? (v mod 2^33))))) =
     value 1 (Z.b2z (v<=?u))).
   rewrite !Z.mod_small,Z.geb_leb by lia. destruct (v<=?u);reflexivity. }
 split;[exact G|].
 assert (Sub:rd d st (id (diff it)) = value 33 ((u-v) mod 2^33)).
 { apply (compute _ _ H _ _ _ _ _ _ D). unfold ev,RV.resize,RV.cast. cbn [evalExpr].
   unfold ev in J,K. rewrite J,K.
   change (value 33 (Z.land ((((u mod 2^33)-(v mod 2^33)) mod 2^33) mod 2^33) (Z.ones 33)) =
     value 33 ((u-v) mod 2^33)).
   rewrite (Z.mod_small u _ U),(Z.mod_small v (2^33) ltac:(lia)),Z.land_ones,!Z.mod_mod by lia. reflexivity. }
 rewrite (proj1 (typed _ _ H _ _ _ _ (width_of _ _ _ D))) in Sub.
 assert (Z0:word st (id (diff it)) = (u-v) mod 2^33) by (unfold word;rewrite Sub;reflexivity).
 pose proof (field _ 33 0 32 (width_of _ _ _ D) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as E.
 rewrite Z0,StqWrite.cut_zero in E by lia.
 destruct (field x 32 0 31 X ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [L M].
 pose proof (join_value d st 31 1 _ _ _ _ ltac:(lia) ltac:(lia) M T) as W.
 rewrite (pair1 _ _ _ L C),StqWrite.cut_zero in W by lia.
 assert (A0:0<=2*(word st (id x) mod 2^31)+pushed st q i<2^32)
   by (pose proof (Z.mod_pos_bound (word st (id x)) (2^31) ltac:(lia));lia).
 pose proof (proj2 (mux _ _ H _ _ _ 32 _ _ _ _ _ _ R ltac:(lia) G E (conj A0 W))) as Out.
 change (rd d st (id (rem it))=value 32
   (if v<=?u then ((u-v) mod 2^33) mod 2^32 else 2*(word st (id x) mod 2^31)+pushed st q i)) in Out.
 rewrite (proj1 (typed _ _ H _ _ _ _ (width_of _ _ _ R))) in Out.
 unfold residual,fits. fold u v.
 unfold word at 1. rewrite Out.
 change ((if v<=?u then ((u-v) mod 2^33) mod 2^32 else 2*(word st (id x) mod 2^31)+pushed st q i) =
   (u-v*Z.b2z (v<=?u)) mod 2^32).
 destruct (v<=?u) eqn:G0.
 - apply Z.leb_le in G0. rewrite (Z.mod_small (u-v) (2^33)) by lia. cbn [Z.b2z]. now rewrite Z.mul_1_r.
 - cbn [Z.b2z]. rewrite Z.mul_0_r,Z.sub_0_r. unfold u,h.
   apply Z.mod_unique_pos with (q:=word st (id x)/2^31);[exact A0|].
   pose proof (Z.div_mod (word st (id x)) (2^31) ltac:(lia)). lia.
Qed.
End Circuit.
Definition nextq q a b := parts (q mod 2^30) (parts (Z.b2z a) (Z.b2z b) 1 1) 30 2.
Lemma nextq_value q a b : nextq q a b = 4*(q mod 2^30) + (2*Z.b2z a + Z.b2z b).
Proof.
 unfold nextq. rewrite pair1 by (destruct a,b;cbn;lia).
 unfold parts. rewrite Z.mod_mod,Z.shiftl_mul_pow2 by lia.
 replace (q mod 2^30 * 2^2) with (4*(q mod 2^30)) by lia.
 remember (q mod 2^30) as z. assert (0<=z) by (subst;apply Z.mod_pos_bound;lia).
 destruct a,b,z;try lia;reflexivity.
Qed.
Lemma two_steps st x q y t :
 0 <= word st (id q) < 2^32 ->
 word st (id t)=residual st x q y 31 ->
 Divider.cycle (word st (id y)) (word st (id x),word st (id q)) =
 (residual st t q y 30,nextq (word st (id q)) (fits st x q y 31) (fits st t q y 30)).
Proof.
 intros Q First.
 set (z:=word st (id q)) in *.
 assert (A:pushed st q 31=z/2^31).
 { unfold pushed,StqWrite.cut. rewrite bitSlice_alt by lia. unfold bitSlice'. fold z.
   apply Z.mod_small. split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia. }
 set (a:=Z.b2z (fits st x q y 31)).
 assert (I:0<=a<2) by (unfold a;destruct (fits _ _ _ _ _);cbn;lia).
 pose proof (Z.div_mod z (2^31) ltac:(lia)).
 pose proof (Z.div_mod z (2^30) ltac:(lia)).
 pose proof (Z.mod_pos_bound z (2^30) ltac:(lia)).
 pose proof (Z.mod_pos_bound z (2^31) ltac:(lia)).
 assert (E:pushed st q 30=z/2^30-2*(z/2^31)).
 { unfold pushed,StqWrite.cut. rewrite bitSlice_alt by lia. unfold bitSlice'. fold z.
   symmetry. apply Z.mod_unique_pos with (q:=z/2^31);lia. }
 set (s:=2*(z mod 2^31)+a).
 assert (D:s/2^31=pushed st q 30).
 { symmetry. apply Z.div_unique_pos with (r:=2*(z mod 2^30)+a);unfold s;lia. }
 assert (M:s mod 2^31=2*(z mod 2^30)+a).
 { symmetry. apply Z.mod_unique_pos with (q:=pushed st q 30);unfold s;lia. }
 assert (J:Divider.step (word st (id y)) (word st (id x),z)=(word st (id t),s)).
 { unfold s,a. rewrite First. unfold Divider.step,Divider.high,residual,fits,h. rewrite A.
   destruct (_ <=? _) eqn:G;reflexivity. }
 unfold Divider.cycle. rewrite J,nextq_value. fold a.
 unfold Divider.step. change Divider.high with (2^31). rewrite D,M.
 unfold residual,fits,h. destruct (_ <=? _);cbn [Z.b2z];f_equal;lia.
Qed.
End ExDivStep.
