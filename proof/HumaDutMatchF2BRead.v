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
From Huma Require Import HumaDutMatchFtq HumaDutMatchF2B HumaDutStqPack HumaDutMatchFtqLogic.
Import StqPack MatchFtq MatchF2B.
Module MatchF2BRead.
Definition head st := word st 268336.
Definition port k := VExprBinOp VBinShr (expr queue) (VExprBinOp VBinMul (low k 3) (RV.num 447)).
Definition inverse := VExprUniOp VUniNeg (RV.resize 4 (join 4 3 (RV.lit 1 0) (node 268336))).
Lemma cert :
  located 871 1073 268336 3 /\
  row_at cells 15 110 = Some (assignment 177196 4 inverse) /\
  row_at cells 64 61 = Some (assignment 177197 1 (bound 177196 3)) /\
  row_at cells 64 62 = Some (assignment 177198 447 (port 177196)) /\
  row_at cells 102 68 = Some (assignment 177200 447 (VExprCond (node 177197) (node 177198) (node 364172))) /\
  row_at cells 106 173 = Some (assignment 177201 447 (VExprCond (upper 177196 3) (node 177200) (node 364173))) /\
  input_at 364172 0 1850 /\ input_at 364173 0 1851.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque queue.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation E := (ev d st).
Lemma queue_shift k q :
  0 <= q < 8 -> E (low k 3) = value 3 (7-q) ->
  E (RV.resize 447 (port k)) = value 447 (entry st q).
Proof.
  intros Q L. pose proof (evaluate _ _ _ H registers) as A. rewrite total in A.
  unfold ev,RV.resize,RV.cast,port in *. cbn [evalExpr sfbits]. rewrite A,L.
  change (Sret (HMapBits (szBAnd
    (Build_SZ (Z.shiftr (pack st queue mod 2^3576)
      ((((7-q) mod 2^3)*447) mod 2^32) mod 2^447) 447 false)
    (Build_SZ (2^447-1) 447 false))) = value 447 (entry st q)).
  rewrite (Z.mod_small (7-q) (2^3) ltac:(lia)),(Z.mod_small ((7-q)*447) (2^32) ltac:(lia)).
  rewrite Pack.mask by (try lia;apply Z.mod_pos_bound;lia). reflexivity.
Qed.
Lemma inv_value x : 0<=x<8 -> rd d st 268336 = value 3 x ->
  E (RV.resize 4 inverse) = value 4 (15-x).
Proof.
  intros X A. unfold ev,inverse,join,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold rd in A. rewrite A.
  assert (K:x=Z.of_nat (Z.to_nat x)) by lia.
  rewrite K. remember (Z.to_nat x) as i. do 8 (destruct i;[reflexivity|]);lia.
Qed.
Theorem read : routed d st -> 0<=head st<8 /\ word st 177201 = entry st (head st).
Proof.
  intro U. destruct cert as (T&I&C&X&M&Y&A&F).
  destruct (PhysicalPc.get _ _ H _ _ _ _ T) as [R V]. split;[exact R|].
  pose proof (compute _ _ H _ _ _ _ _ _ I (inv_value _ R V)) as D.
  destruct (valid d st 177196 3 (head st) (or_introl eq_refl) R D) as [Q [G L]].
  pose proof (compute _ _ H _ _ _ _ _ _ C L) as K.
  pose proof (compute _ _ H _ _ _ _ _ _ X (queue_shift _ _ R Q)) as Raw.
  assert (B:0<=entry st (head st)<2^447) by (apply Z.mod_pos_bound;lia).
  pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ M ltac:(lia) B K Raw (U _ _ _ A)) as Mid.
  pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ Y ltac:(lia) B G Mid (U _ _ _ F)) as Out.
  exact (MatchFtqBus.same d st 177201 447 _ (conj B Out)).
Qed.
End Run.
End MatchF2BRead.
