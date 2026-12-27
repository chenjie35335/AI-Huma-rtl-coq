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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
From Huma Require Import HumaDutStqHistory HumaDutStoreBus HumaDutStoreDecode
 HumaDutStoreDecodeData HumaDutLoadAddress.
From Huma Require Import HumaDutStqCommit HumaDutStqGates0 HumaDutStqGates1
  HumaDutStqEffects HumaDutLoadHistory HumaDutLoadFetch HumaDutLoadDecode
  HumaDutNpc HumaDutNpcRob HumaDutEdgeRetire.
Import StqTrace StqCommit StqHistory StqWrite.
From Huma Require Import HumaDutStqProtocol HumaDutReadRoute.
Import StqProtocol LoadLogic.
Module SqWbd.
(* Unlike the 166-bit entry mux, this packed WBD vector is indexed in
   ascending order by the six-bit qid, without complementing the index. *)
Definition bitmap := Eval vm_compute in
  match row_at cells 218 300 with
  | Some (RV.Eqn _ _ _ _ (VExprBinOp VBinBAnd (VExprCast _ (VExprBinOp VBinShr e _)) _)) =>
    reify (bank 856) (bank 857) e
  | _ => Leaf 0 0 end.
Lemma registers : ok bitmap.
Proof. vm_compute;reflexivity. Qed.
Lemma total : size bitmap = 64.
Proof. vm_compute;reflexivity. Qed.
Definition member q :=
  match at_offset bitmap q with
  | Some (k,w) => (k =? base q + 23) && (w =? 1)
  | _ => false end.
Lemma all_members : forallb (fun n => member (Z.of_nat n)) (seq 0 64) = true.
Proof. vm_compute;reflexivity. Qed.
Definition wbd st q := ff st q 23 1 =? 1.
Local Opaque bitmap.
Lemma shifted st q :
  0 <= q < 64 ->
  Z.shiftr (pack st bitmap mod 2^64) q mod 2^1 = Z.b2z (wbd st q).
Proof.
  intro Q. pose proof (proj1 (forallb_forall _ _) all_members (Z.to_nat q)
    (proj2 (in_seq 64 0 (Z.to_nat q)) ltac:(lia))) as E.
  cbv beta in E. rewrite Z2Nat.id in E by lia. unfold member in E.
  destruct (at_offset bitmap q) as [[k w]|] eqn:T;[|discriminate E].
  rewrite andb_true_iff,!Z.eqb_eq in E. destruct E as [-> ->].
  pose proof (proj2 (proj2 (leaf_bits st _ _ _ _ registers T)) 0 ltac:(lia)) as X.
  replace (Z.b2z (wbd st q)) with (ff st q 23 1).
  - unfold ff. apply Z.bits_inj. intro j. destruct (Z_lt_ge_dec j 0).
    + now rewrite !Z.testbit_neg_r by lia.
    + destruct (Z_lt_ge_dec j 1).
      * assert (j=0) as -> by lia. rewrite !Z.mod_pow2_bits_low,Z.shiftr_spec,Z.mod_pow2_bits_low by lia.
        exact X.
      * now rewrite !Z.mod_pow2_bits_high by lia.
  - unfold wbd. assert (0<= ff st q 23 1 <2) by (unfold ff;apply Z.mod_pos_bound;lia).
    assert (ff st q 23 1=0 \/ ff st q 23 1=1) as [-> | ->] by lia;reflexivity.
Qed.
Definition wb_expr i :=
  VExprBinOp VBinShr (expr bitmap) (VExprBinOp VBinMul (tap_expr 6 (StqRead.idx (bus i))) (RV.num 1)).
Lemma selected d st i k : observed d st -> (i<8)%nat ->
   drives k 1 (wb_expr i) -> flag st (id k) = wbd st (qid st i).
Proof.
  intros H N D. pose proof (evaluate _ _ _ H registers) as A. rewrite total in A.
  destruct (good_tap _ _ H 6 _ ltac:(lia) (proj1 (StqTrace.cert i N))) as [Q L].
  fold (StqRead.index st (bus i)) in Q,L. fold (qid st i) in Q,L.
  apply (ReadRoute.bit_value d st). apply (compute _ _ H _ _ _ _ _ _ D).
  unfold ev,RV.resize,RV.cast,wb_expr in *. cbn [evalExpr sfbits]. rewrite A,L.
  set (q:=qid st i) in *.
  change (Sret (HMapBits (szBAnd (Build_SZ (Z.shiftr (pack st bitmap mod 2^64)
      (((q mod 2^6)*1) mod 2^32) mod 2^1) 1 false) (Build_SZ (2^1-1) 1 false))) = value 1 (Z.b2z (wbd st q))).
  rewrite (Z.mod_small q _ Q),Z.mul_1_r,(Z.mod_small q (2^32) ltac:(lia)),(shifted st q Q).
  destruct (wbd st q);reflexivity.
Qed.
End SqWbd.
