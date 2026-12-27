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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutStqPack HumaDutLoadCore.
Import StqPack.
From Huma Require Import HumaDutMatchFtqLogic HumaDutMatchFtqEdge.
Import LoadLogic MatchFtqBus.
From Huma Require Import HumaDutArbBus HumaDutStqWrite.
Import ArbBus.
From Huma Require Import HumaDutPclenFifoData.
Import PclenFifoData.
Module PclenFifoRead.
Local Opaque data regs.
Definition head st := word st 268336.
Definition entry st q := word st (268328+q).
Definition invert := VExprUniOp VUniNeg (RV.resize 4
  (join 4 3 (RV.lit 1 0) (node 268336))).
Definition access := VExprBinOp VBinShr (expr regs)
  (VExprBinOp VBinMul (low 177196 3) (RV.num 1151)).
Lemma cert :
  located 871 1073 268336 3 /\
  row_at cells 15 110 = Some (assignment 177196 4 invert) /\
  row_at cells 64 61 = Some (assignment 177197 1 (FtqPcIndex.bound 177196 3)) /\
  row_at cells 64 60 = Some (assignment 173305 1151 access) /\
  row_at cells 102 67 = Some (assignment 173306 1151
    (VExprCond (node 177197) (node 173305) (node 364008))) /\
  row_at cells 106 172 = Some (assignment 173307 1151
    (VExprCond (FtqPcIndex.upper 177196 3) (node 173306) (node 364009))) /\
  input_at 364008 0 1704 /\ input_at 364009 0 1705.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma decode d st x : 0<=x<8 -> rd d st 268336 = value 3 x ->
  ev d st (RV.resize 4 invert) = value 4 (15-x).
Proof.
  intros X A. unfold ev,invert,join,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold rd in A. rewrite A.
  assert (K:x=Z.of_nat (Z.to_nat x)) by lia.
  rewrite K. remember (Z.to_nat x) as i. do 8 (destruct i;[reflexivity|]);lia.
Qed.
Lemma size_regs : width regs = 9208.
Proof. reflexivity. Qed.
Lemma field_regs q : 0<=q<8 -> field regs (ofs q) 1151 = Some (Some (src q)) /\ proper 1151 (src q).
Proof.
  intro X. assert (K:q=Z.of_nat (Z.to_nat q)) by lia.
  rewrite K. remember (Z.to_nat q) as i. do 8 (destruct i;[vm_compute;auto|]);lia.
Qed.
Lemma selected d st q : observed d st -> 0<=q<8 ->
  ev d st (low 177196 3) = value 3 (7-q) ->
  ev d st (RV.resize 1151 access) = value 1151 (entry st q).
Proof.
  intros H Q A. destruct (field_regs _ Q) as [F _].
  pose proof (ArbBus.slice d st regs (ofs q) 1151 (Some (src q)) H reg_valid ltac:(unfold ofs;lia)
   ltac:(lia) ltac:(rewrite size_regs;unfold ofs;lia) F) as E.
  change (StqWrite.cut (val st regs) (ofs q) 1151 = entry st q) in E.
  unfold StqWrite.cut in E. rewrite bitSlice_alt in E by (unfold ofs;lia).
  unfold bitSlice' in E. replace (ofs q+1151-ofs q) with 1151 in E by lia.
  rewrite <- Z.shiftr_div_pow2 in E by (unfold ofs;lia).
  pose proof (ArbBus.evaluate d st _ H reg_valid) as B. rewrite size_regs in B. destruct B as [R B].
  unfold ev,access,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite A,B.
  change (Sret (HMapBits (szBAnd
    (szCastV (Build_SZ 1151 32 false)
      (Build_SZ (Z.shiftr (val st regs mod 2^9208) ((((7-q) mod 2^3)*1151) mod 2^32)) (8*1151) false))
    (Build_SZ (2^1151-1) 1151 false))) = value 1151 (entry st q)).
  rewrite (Z.mod_small _ _ R). clear R A B. rewrite (Z.mod_small (7-q) (2^3) ltac:(lia)),
    (Z.mod_small ((7-q)*1151) (2^32) ltac:(lia)),trunc by lia.
  rewrite Pack.mask by (try lia;apply Z.mod_pos_bound;lia). now rewrite <- E.
Qed.
Theorem read d st : observed d st -> routed d st ->
  0<=head st<8 /\ word st 173307 = entry st (head st).
Proof.
  intros H U. destruct cert as (T&I&C&X&M&Y&V&W).
  destruct (good_tap d st H 3 (Tap 268336 3 None 871 1073) ltac:(lia) (conj T eq_refl)) as [R E].
  change (0<=head st<8) in R. change (rd d st 268336 = value 3 (head st)) in E.
  split;[exact R|].
  pose proof (compute _ _ H _ _ _ _ _ _ I (decode d st _ R E)) as D.
  destruct (FtqPcIndex.valid d st 177196 3 (head st) (or_introl eq_refl) R D) as [Q [G L]].
  pose proof (compute _ _ H _ _ _ _ _ _ C L) as K.
  pose proof (compute _ _ H _ _ _ _ _ _ X (selected _ _ _ H R Q)) as Raw.
  pose proof (proj1 (good_tap d st H 1151 _ ltac:(lia) (proj2 (field_regs _ R)))) as B.
  pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ M ltac:(lia) B K Raw (U _ _ _ V)) as Mid.
  exact (same d st 173307 1151 _ (conj B (mux_value _ _ H _ _ _ _ _ _ _ _ Y ltac:(lia) B G Mid (U _ _ _ W)))).
Qed.
End PclenFifoRead.
