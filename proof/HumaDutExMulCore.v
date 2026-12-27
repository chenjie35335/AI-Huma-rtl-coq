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
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutStatusBits HumaDutExMulMask HumaDutExMulProduct.
From Huma Require HumaMul.
Module ExMulCore.
Import StatusBits ExMulProduct.
Record unit := Unit {
  func:link; source1:link; source2:link; isword:link;
  eq2:link; eq1:link; eq0:link; either:link; neg1:link; neg2:link; prod:link;
  half:link; inner:link; result:link; unknown:link }.
Definition lo t := tap_expr 2 (ReadZero.t (func t) 3 0).
Definition msb a := tap_expr 1 (ReadZero.t a 32 31).
Definition short (l:link) :=
  let s:=ExMulMask.Pin 1 (ReadZero.t l 64 15) in
  let t:=ExMulMask.Cat s s in let u:=ExMulMask.Cat t t in
  ExMulMask.Cat s (ExMulMask.Cat (ExMulMask.Cat u u)
    (ExMulMask.Cat u (ExMulMask.Cat t (ExMulMask.Cat s (ExMulMask.Pin 16 (ReadZero.t l 64 0)))))).
Definition checked t :=
  proper 2 (ReadZero.t (func t) 3 0) /\ atwidth (source1 t) 32 /\ atwidth (source2 t) 32 /\
  atwidth (isword t) 1 /\ atwidth (prod t) 64 /\ atwidth (result t) 32 /\
  input_at (id (unknown t)) (page (unknown t)) (idx (unknown t)) /\
  drives (eq2 t) 1 (VExprBinOp VBinEq (lo t) (RV.lit 2 2)) /\
  drives (eq1 t) 1 (VExprBinOp VBinEq (lo t) (RV.lit 2 1)) /\
  drives (eq0 t) 1 (VExprUniOp VUniNot (lo t)) /\
  drives (either t) 1 (VExprBinOp VBinLOr (op (eq1 t)) (op (eq2 t))) /\
  drives (neg1 t) 1 (la (op (either t)) (msb (source1 t))) /\
  drives (neg2 t) 1 (la (op (eq1 t)) (msb (source2 t))) /\
  drives (prod t) 64 (mul (op (neg1 t)) (op (source1 t)) (op (neg2 t)) (op (source2 t))) /\
  drives (half t) 32 (VExprCond (op (eq0 t)) (tap_expr 32 (ReadZero.t (prod t) 64 0))
    (tap_expr 32 (ReadZero.t (prod t) 64 32))) /\
  drives (inner t) 32 (VExprCond (op (isword t)) (op (unknown t)) (op (half t))) /\
  ExMulMask.valid (short (prod t)) /\
  drives (result t) 32 (VExprCond (op (isword t)) (ExMulMask.expr (short (prod t))) (op (inner t))).
Definition port0 := Unit (L 236250 849 278) (L 236262 849 290) (L 236264 849 292) (L 236254 849 282)
  (L 56631 7 563) (L 56633 7 564) (L 56638 7 565) (L 56632 25 1059)
  (L 56634 93 98) (L 56635 25 1060) (L 56636 103 1094)
  (L 324543 107 841) (L 324544 114 517) (L 324545 118 335) (L 379849 7 1503).
Definition port2 := Unit (L 236772 849 800) (L 236784 849 812) (L 236786 849 814) (L 236776 849 804)
  (L 56716 7 641) (L 56718 7 642) (L 56722 7 643) (L 56717 27 33)
  (L 56719 93 170) (L 56720 27 34) (L 56721 103 1151)
  (L 324231 107 874) (L 324232 114 536) (L 324233 118 348) (L 379798 7 1452).
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Local Notation E := (ev d st).
Local Notation R := (rd d st).
Lemma sign_bit a : atwidth a 32 ->
  E (msb a) = value 1 (Z.b2z (Z.testbit (word st (id a)) 31)).
Proof.
  intro T. assert (V:proper 1 (ReadZero.t a 32 31)).
  { split; [exact T|cbn; repeat split;discriminate]. }
  pose proof (good_tap d st H 1 (ReadZero.t a 32 31) ltac:(lia)
      V) as [_ Q].
  unfold msb. rewrite Q.
  change (pick st 1 (ReadZero.t a 32 31)) with (bitSlice (word st (id a)) 31 32).
  rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.testbit_spec' by lia. reflexivity.
Qed.
Definition low c := match c with HumaMul.MUL => true | _ => false end.
Lemma control t c : checked t -> field (word st (id (func t))) 0 2 = HumaMul.code c ->
  B (id (eq0 t)) (low c) /\ B (id (either t)) (HumaMul.s1 c) /\ B (id (eq1 t)) (HumaMul.s2 c).
Proof.
  intros (W & _ & _ & _ & _ & _ & _ & A & C & D & F & _) U.
  pose proof (proj2 (good_tap d st H 2 _ ltac:(lia) W)) as V.
  change (E (lo t) = value 2 (field (word st (id (func t))) 0 2)) in V. rewrite U in V.
  assert (Y:B (id (eq1 t)) (HumaMul.s2 c)).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ C). unfold ev,RV.resize,RV.cast. cbn [evalExpr].
    fold (ev d st). rewrite V. destruct c;reflexivity. }
  assert (X:B (id (eq2 t)) (HumaMul.code c =? 2)).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ A). unfold ev,RV.resize,RV.cast. cbn [evalExpr].
    fold (ev d st). rewrite V. destruct c;reflexivity. }
  split.
  - apply (Frame.compute _ _ H _ _ _ _ _ _ D). unfold ev,RV.resize,RV.cast. cbn [evalExpr].
    fold (ev d st). rewrite V. destruct c;reflexivity.
  - split;[|exact Y]. apply (Frame.compute _ _ H _ _ _ _ _ _ F).
    unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr]. unfold PhysicalGuard.read in X,Y.
    rewrite X,Y. destruct c;reflexivity.
Qed.
Definition expected t c := HumaMul.expected c (word st (id (source1 t))) (word st (id (source2 t))).
Lemma halves t c : checked t -> field (word st (id (func t))) 0 2 = HumaMul.code c ->
  Select.good d st 32 (op (half t)) (expected t c).
Proof.
  intros K U. destruct (control _ _ K U) as [M [N O]].
  destruct K as (_ & X & Y & _ & P & _ & _ & _ & _ & _ & _ & A & C & D & F & _).
  pose proof (logical d st H _ _ _ (HumaMul.s1 c) (Z.testbit (word st (id (source1 t))) 31)
     A N (sign_bit _ X)) as G1.
  pose proof (logical d st H _ _ _ (HumaMul.s2 c) (Z.testbit (word st (id (source2 t))) 31)
     C O (sign_bit _ Y)) as G2.
  set (x:=word st (id (source1 t))) in *. set (y:=word st (id (source2 t))) in *.
  pose proof (ExMulProduct.product d st H _ _ _ _ _ c x y D
    (PhysicalPc.get _ _ H _ _ _ _ X) (PhysicalPc.get _ _ H _ _ _ _ Y) G1 G2) as R0.
  rewrite (proj1 (typed _ _ H _ _ _ _ P)) in R0.
  assert (Q:word st (id (prod t)) = HumaMul.product c x y mod 2^64).
  { unfold word at 1. rewrite R0. reflexivity. }
  assert (L:proper 32 (ReadZero.t (prod t) 64 0)) by (split; [exact P|cbn;repeat split;discriminate]).
  assert (J:proper 32 (ReadZero.t (prod t) 64 32)) by (split; [exact P|cbn;repeat split;discriminate]).
  pose proof (LoadLogic.mux d st H _ _ _ 32 _ _ _ _ _ _ F ltac:(lia) M
    (good_tap _ _ H 32 _ ltac:(lia) L) (good_tap _ _ H 32 _ ltac:(lia) J)) as Z.
  change (Select.good d st 32 (op (half t)) (if low c then field (word st (id (prod t))) 0 32
    else field (word st (id (prod t))) 32 32)) in Z.
  rewrite Q in Z. unfold field in Z. rewrite !bitSlice_alt in Z by lia. unfold bitSlice' in Z.
  change (Select.good d st 32 (op (half t))
    (if low c then (HumaMul.product c x y mod 2^64 / 1) mod 2^32
     else (HumaMul.product c x y mod 2^64 / 2^32) mod 2^32)) in Z.
  rewrite Z.div_1_r,HumaMul.halves in Z.
  assert (Z0:forall z, (z mod 2^64) mod 2^32 = z mod 2^32) by (intro z;symmetry;apply Znumtheory.Zmod_div_mod;try lia;exists (2^32);reflexivity). rewrite Z0 in Z.
  destruct c;exact Z.
Qed.
Lemma skip l a f e x :
  drives l 32 (VExprCond (op a) e (op f)) -> B (id a) false ->
  (exists v, E e = Sret v) -> Select.good d st 32 (op f) x ->
  Select.good d st 32 (op l) x.
Proof.
  intros T M [v V] [U Y]. split;[exact U|].
  apply (Frame.compute _ _ H _ _ _ _ _ _ T).
  apply Pack.resize_same;[lia|exact U|].
  change (E (op a) = value 1 0) in M.
  unfold ev. cbn [evalExpr]. fold (ev d st). rewrite M,V,Y. reflexivity.
Qed.
Theorem exact_result t c :
  Bus.routed d st -> checked t -> field (word st (id (func t))) 0 2 = HumaMul.code c ->
  flag st (id (isword t)) = false -> word st (id (result t)) = expected t c.
Proof.
  intros I K U W. pose proof (halves _ _ K U) as T.
  destruct K as (_ & _ & _ & X & _ & P & J & _ & _ & _ & _ & _ & _ & _ & _ & A & C & D).
  pose proof (tap_bit _ _ H _ _ _ X) as M. rewrite W in M.
  pose proof (skip _ _ _ _ _ A M (I _ _ _ J) T) as Y.
  pose proof (proj2 (ExMulMask.payload _ _ H _ C)) as E0.
  pose proof (skip _ _ _ _ _ D M (ex_intro _ _ E0) Y) as F.
  exact (UValue.pin_value _ _ H _ _ _ _ P (proj2 F)).
Qed.
End Run.
Lemma checked0 : checked port0. Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma checked2 : checked port2. Proof. vm_compute;repeat constructor;discriminate. Qed.
End ExMulCore.
