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
Module ExDivRefArith.
Import ExDivRef.
Definition ref_div := VExprCond (node 215215) (VExprBinOp VBinDiv (node 215200) (node 215215)) (node 362257).
Definition ref_rem := VExprCond (node 215215) (VExprBinOp VBinRem (node 215200) (node 215215)) (node 362259).
Definition signed_rem := VExprCond (Select.sign (node 215215))
 (VExprBinOp VBinRem (Select.sign (node 215200)) (Select.sign (node 215215))) (node 362258).
Lemma norm w z : 0<w -> signExtend w z mod 2^w = z mod 2^w.
Proof.
 intro W. unfold signExtend. rewrite Zminus_mod,Zmod_mod,<-Zminus_mod.
 now replace (z + 2^(w-1) - 2^(w-1)) with z by ring.
Qed.
Lemma number z : 0<=z<2^32 -> signExtend 32 (z mod 2^32) = Divider.number true z.
Proof.
 intro Z0. rewrite (Z.mod_small _ _ Z0). unfold signExtend,Divider.number,Divider.neg.
 cbn [andb]. destruct (Divider.high <=? z) eqn:E;unfold Divider.high in E;unfold Divider.radix.
 - apply Z.leb_le in E.
   assert ((z+2^(32-1)) mod 2^32=z-2147483648) as -> by
    (symmetry;apply Z.mod_unique_pos with (q:=1);lia). lia.
 - apply Z.leb_gt in E. rewrite Z.mod_small by lia. lia.
Qed.
Lemma snz z : 0<=z<2^32 -> z<>0 ->
 (signExtend 32 (z mod 2^32) =? 0)=false.
Proof.
 intros Z0 Y. rewrite number by exact Z0. apply Z.eqb_neq.
 unfold Divider.number,Divider.radix. destruct (Divider.neg true z);lia.
Qed.
Section Circuit.
Variables d st:State.
Hypotheses (H:observed d st) (R:routed d st) (NZ:y st<>0).
Lemma direct k w p n e u :
 row_at cells p n=Some (assignment k w e) ->
 ev d st (RV.resize w e) = value w u -> word st k=u.
Proof.
 intros D V. pose proof (compute _ _ H _ _ _ _ _ _ D V) as E.
 assert (T:located p n k w) by (unfold located;rewrite D;split;reflexivity).
 rewrite (proj1 (typed _ _ H _ _ _ _ T)) in E. unfold word at 1. rewrite E;reflexivity.
Qed.
Lemma unsigned_value :
 word st 61175 = (x st / y st) mod 2^32 /\ word st 64449 = (x st mod y st) mod 2^32.
Proof.
 destruct (bx _ _ H) as [X P]. destruct (by0 _ _ H) as [Y Q].
 assert (E:(y st mod 2^32 =? 0)=false) by (rewrite Z.mod_small by lia;apply Z.eqb_neq;assumption).
 split.
 - apply (direct 61175 32 826 359 ref_div _ ltac:(vm_compute;reflexivity)).
   destruct (R 362257 0%nat 95%nat ltac:(vm_compute;reflexivity)) as [a A].
   unfold ev,ref_div,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in P,Q,A. rewrite P,Q,A.
   cbn [value bits hbits sfbits sz_is_zero SZ_sz_ops szIsZero szNorm szNormZ szNormS szof snof zof sz_signed szSigned]. unfold szNormZ. cbn [zof szof]. unfold szNormZ. cbn [zof szof]. rewrite E.
   change (value 32 (Z.land (((x st mod 2^32 / (y st mod 2^32)) mod 2^32) mod 2^32) (Z.ones 32)) =
         value 32 ((x st/y st) mod 2^32)).
   rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y) by lia;reflexivity.
 - apply (direct 64449 32 826 361 ref_rem _ ltac:(vm_compute;reflexivity)).
   destruct (R 362259 0%nat 97%nat ltac:(vm_compute;reflexivity)) as [a A].
   unfold ev,ref_rem,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in P,Q,A. rewrite P,Q,A.
   cbn [value bits hbits sfbits sz_is_zero SZ_sz_ops szIsZero szNorm szNormZ szNormS szof snof zof sz_signed szSigned]. unfold szNormZ. cbn [zof szof]. rewrite E.
   change (value 32 (Z.land ((Z.rem (x st mod 2^32) (y st mod 2^32) mod 2^32) mod 2^32) (Z.ones 32)) =
         value 32 ((x st mod y st) mod 2^32)).
   rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y),Z.rem_mod_nonneg by lia;reflexivity.
Qed.
Lemma signed_remainder : word st 62806 =
 Z.rem (Divider.number true (x st)) (Divider.number true (y st)) mod 2^32.
Proof.
 destruct (bx _ _ H) as [X P]. destruct (by0 _ _ H) as [Y Q].
 apply (direct 62806 32 826 360 signed_rem _ ltac:(vm_compute;reflexivity)).
 destruct (R 362258 0%nat 96%nat ltac:(vm_compute;reflexivity)) as [a A].
 unfold ev,signed_rem,Select.sign,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in P,Q,A. rewrite P,Q,A.
 cbn [value bits hbits sfbits sz_is_zero SZ_sz_ops szIsZero szNorm szNormZ szNormS szof snof zof sz_signed szSigned].
 unfold szNormS,szNormZ. cbn [zof szof]. rewrite (snz _ Y NZ).
 change (value 32 (Z.land (signExtend 32 (Z.rem (signExtend 32 (x st mod 2^32))
      (signExtend 32 (y st mod 2^32)) mod 2^32) mod 2^32) (Z.ones 32)) =
      value 32 (Z.rem (Divider.number true (x st)) (Divider.number true (y st)) mod 2^32)).
 rewrite norm,Z.land_ones,!Z.mod_mod,(number _ X),(number _ Y) by lia;reflexivity.
Qed.
End Circuit.
End ExDivRefArith.
