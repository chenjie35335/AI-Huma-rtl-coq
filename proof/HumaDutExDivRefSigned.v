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
(* The actual MExtension multiplexers from CheckerWithAction.sv, lines
   5171-5174, 5277, 5380-5381, 5484, in the joined generated netlist. *)
From Huma Require Import HumaDutExDivRef HumaDutExDivStep.
From Huma Require Import HumaDutExDivRefArith HumaDutStqWrite.
Module ExDivRefSigned.
Import ExDivRef ExDivRefArith.
Definition sx k := Select.sign (join 33 32 (VExprPriSelectConstRange (node k) (RV.num 31) (RV.num 31)) (node k)).
Definition raw k := RV.resize 33 (sx k).
Definition negative k := VExprPriSelectConstRange (raw k) (RV.num 32) (RV.num 32).
Definition absval k := VExprCond (negative k) (RV.resize 33 (VExprUniOp VUniMinus (raw k))) (raw k).
Definition quot := VExprBinOp VBinDiv (absval 215200) (absval 215215).
Definition sign_flip := VExprBinOp VBinBXor (negative 215200) (negative 215215).
Definition fixup := VExprCond sign_flip (VExprUniOp VUniMinus quot) quot.
Definition operation := VExprCond (sx 215215) fixup (node 362256).
Definition ext z := (if Divider.neg true z then 2^32 else 0)+z.
Definition sv w z := Sret (HMapBits (Build_SZ z w true)) : trsOk State.
Lemma ext_ok z: 0<=z<2^32 -> 0<=ext z<2^33 /\
 signExtend 33 (ext z mod 2^33)=Divider.number true z.
Proof.
 intro Z0. unfold ext, Divider.number,Divider.radix. destruct (Divider.neg true z);
 split;try lia;unfold signExtend;rewrite (Z.mod_small (_ + z) (2^33)) by lia.
 - replace (2^32+z+2^(33-1)) with (z+1*2^33) by lia.
   rewrite Z.mod_add,Z.mod_small by lia. lia.
 - rewrite Z.mod_small by lia. lia.
Qed.
Section Circuit.
Variables d st:State.
Hypotheses (H:observed d st) (R:routed d st) (NZ:y st<>0).
Local Notation E := (ev d st).
Lemma ext_eval k p n z : located p n k 32 -> z=word st k -> E (sx k)=sv 33 (ext z).
Proof.
 intros K ->. destruct (PhysicalPc.get _ _ H _ _ _ _ K) as [Z0 V].
 pose proof (proj2 (ExDivStep.field _ _ H (L k p n) 32 31 1 K ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))) as T.
 pose proof (join_value d st 1 32 _ (node k) _ _ ltac:(lia) ltac:(lia) T V) as Y.
 change (E (join 33 32 (VExprPriSelectConstRange (node k) (RV.num 31) (RV.num 31)) (node k))
    = value 33 (parts (StqWrite.cut (word st k) 31 1) (word st k) 1 32)) in Y.
 unfold sx,Select.sign,ev. cbn [evalExpr]. unfold ev in Y. rewrite Y.
 set (v:=word st k) in *.
 change (sv 33 (parts (StqWrite.cut v 31 1) v 1 32) = sv 33 (ext v)).
 unfold parts, StqWrite.cut,ext,Divider.neg,Divider.high.
 rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite (Z.mod_small _ _ Z0).
 cbn [andb]. destruct (2147483648 <=? v) eqn:N.
 - apply Z.leb_le in N. assert (v/2^31=1) as -> by (symmetry;apply Z.div_unique_pos with (r:=v-2^31);lia).
   change (sv 33 (Z.lor (2^32) v) = sv 33 (2^32+v)).
   assert (D:Z.land (2^32) v=0).
   { replace (2^32) with (Z.shiftl 1 32) by reflexivity. apply Z.bits_inj'. intros i I. rewrite Z.land_spec,Z.bits_0. destruct (Z.lt_ge_cases i 32).
     - rewrite Z.shiftl_spec_low by lia. reflexivity.
     - rewrite <- (Z.mod_small _ _ Z0),Z.mod_pow2_bits_high by lia. apply andb_false_r. }
   rewrite <- Z.lxor_lor,<- Z.add_nocarry_lxor by exact D. reflexivity.
 - apply Z.leb_gt in N. rewrite Z.div_small by lia. reflexivity.
Qed.
Lemma abs_eval k z : 0<=z<2^32 -> E (sx k)=sv 33 (ext z) ->
 E (negative k)=value 1 (Z.b2z (Divider.neg true z)) /\ E (absval k)=value 33 (Divider.mag true z).
Proof.
 intros Z0 X. destruct (ext_ok _ Z0) as [B _].
 assert (A:E (raw k)=value 33 (ext z)).
 { unfold raw,ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in X. rewrite X.
   change (value 33 (Z.land (signExtend 33 (ext z mod 2^33) mod 2^33) (Z.ones 33)) = value 33 (ext z)).
   rewrite norm,Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ B) by lia;reflexivity. }
 assert (N:E (negative k)=value 1 (Z.b2z (Divider.neg true z))).
 { unfold negative,ev. cbn [evalExpr]. unfold ev in A. rewrite A.
   change (value 1 (bitSlice (ext z mod 2^33) 32 33)=value 1 (Z.b2z (Divider.neg true z))).
   rewrite bitSlice_alt,(Z.mod_small _ _ B) by lia. unfold bitSlice',ext.
   destruct (Divider.neg true z).
   - assert ((2^32+z)/2^32=1) as -> by (symmetry;apply Z.div_unique_pos with (r:=z);lia). reflexivity.
   - rewrite Z.div_small by lia;reflexivity. }
 split;[exact N|].
 unfold absval,ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in N,A. rewrite N,A.
 unfold Divider.mag,ext,Divider.radix. destruct (Divider.neg true z) eqn:G;[|reflexivity].
 change (value 33 (Z.land (((-(2^32+z)) mod 2^33) mod 2^33) (Z.ones 33)) =
   value 33 ((0-z) mod 4294967296)).
 unfold Divider.neg,Divider.high in G. apply andb_true_iff in G as [_ G]. apply Z.leb_le in G.
 rewrite Z.land_ones,!Z.mod_mod by lia. replace ((0-z) mod 4294967296) with (2^32-z)
  by (apply Z.mod_unique_pos with (q:= -1);lia).
 f_equal. symmetry. apply Z.mod_unique_pos with (q:= -1);lia.
Qed.
Definition trunc_q :=
 let a:=x st in let b:=y st in
 let q:=Divider.mag true a/Divider.mag true b in
 if xorb (Divider.neg true a) (Divider.neg true b) then -q else q.
Lemma arithmetic : E fixup = value 33 trunc_q.
Proof.
 pose proof (proj1 (bx _ _ H)) as X. pose proof (proj1 (by0 _ _ H)) as Y.
 destruct (abs_eval _ _ X (ext_eval 215200 826 228 (x st) ltac:(vm_compute;auto) eq_refl)) as [A P].
 destruct (abs_eval _ _ Y (ext_eval 215215 826 229 (y st) ltac:(vm_compute;auto) eq_refl)) as [B Q].
 pose proof (proj1 (Divider.magnitude true _ X)) as L.
 pose proof (proj1 (Divider.magnitude true _ Y)) as M. unfold Divider.radix in L,M.
 assert (D:E quot=value 33 (Divider.mag true (x st)/Divider.mag true (y st))).
 { unfold quot,ev. cbn [evalExpr]. unfold ev in P,Q. rewrite P,Q.
   change (value 33 ((Divider.mag true (x st) mod 2^33)/(Divider.mag true (y st) mod 2^33))=
      value 33 (Divider.mag true (x st)/Divider.mag true (y st))).
   rewrite !Z.mod_small by lia;reflexivity. }
 pose (b:=xorb (Divider.neg true (x st)) (Divider.neg true (y st))).
 assert (S:E sign_flip=value 1 (Z.b2z b)).
 { unfold sign_flip,b,ev. cbn [evalExpr]. unfold ev in A,B. rewrite A,B.
   destruct (Divider.neg true (x st)),(Divider.neg true (y st));reflexivity. }
 unfold fixup,ev. cbn [evalExpr]. unfold ev in D,S. rewrite D,S.
 unfold trunc_q. fold b. destruct b;reflexivity.
Qed.
Lemma actual : word st 59495 = trunc_q mod 2^33.
Proof.
 apply (direct d st H 59495 33 826 356 operation _ ltac:(vm_compute;reflexivity)).
 destruct (R 362256 0%nat 94%nat ltac:(vm_compute;reflexivity)) as [a A].
 pose proof (ext_eval 215215 826 229 (y st) ltac:(vm_compute;auto) eq_refl) as V.
 pose proof arithmetic as T.
 unfold operation,ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in V,T. unfold rd in A.
 rewrite V,T. unfold node. cbn [evalExpr]. rewrite A.
 cbn [sv value bits hbits sfbits sz_is_zero SZ_sz_ops szIsZero szNorm szNormZ szNormS szof snof zof].
 unfold szNormS,szNormZ. cbn [zof szof].
 pose proof (proj1 (by0 _ _ H)) as Y.
 pose proof (snz _ Y NZ) as B. rewrite (number _ Y) in B.
 rewrite (proj2 (ext_ok _ Y)),B.
 change (value 33 (Z.land ((trunc_q mod 2^33) mod 2^33) (Z.ones 33))=value 33 (trunc_q mod 2^33)).
 rewrite Z.land_ones,!Z.mod_mod by lia;reflexivity.
Qed.
Lemma quotient : StqWrite.cut (word st 59495) 0 32 =
 (Divider.number true (x st) ÷ Divider.number true (y st)) mod Divider.radix.
Proof.
 rewrite actual,StqWrite.cut_zero by lia.
 replace (trunc_q mod 2^33 mod 2^32) with (trunc_q mod 2^32)
  by (apply Znumtheory.Zmod_div_mod;[lia|lia|exists 2;reflexivity]).
 destruct (Divider.magnitude true _ (proj1 (bx _ _ H))) as [X [U _]].
 destruct (Divider.magnitude true _ (proj1 (by0 _ _ H))) as [Y [V [B _]]].
 assert (M:0<Divider.mag true (y st)) by lia.
 rewrite U,V. unfold trunc_q.
 destruct (Divider.neg true (x st)),(Divider.neg true (y st));cbn [xorb];
  rewrite ?Z.quot_opp_l,?Z.quot_opp_r,?Z.opp_involutive,Z.quot_div_nonneg by lia;reflexivity.
Qed.
End Circuit.
End ExDivRefSigned.
