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
From Huma Require Import HumaDutExAlu HumaDutExAluTree HumaDutExAluLogic HumaDutExMulMask
 HumaDutExMulWinner HumaDutExMulResult HumaDutStatusBits.
Module ExAluAdd.
Import ExAlu ExAluLogic StatusBits.
Record adder := Adder { signext:link; unknown:link; mid:link; upper:link; shifted:link;
  sub:link; plus:link; answer:link }.
Definition sign16 l :=
  let e:=ExMulMask.Pin 1 (ReadZero.t l 32 15) in
  let a:=ExMulMask.Cat e e in let b:=ExMulMask.Cat a a in
  let c:=ExMulMask.Cat b b in ExMulMask.Cat c c.
Definition high l := ReadZero.t l 32 16.
Definition low l := ReadZero.t l 32 0.
Definition amount u := ReadZero.t (ctrl u) 36 33.
Definition shift u r :=
  let n:=tap_expr 2 (amount u) in
  VExprBinOp VBinShl (join 32 16 (op (upper r)) (tap_expr 16 (low (out (pa u)))))
     (VExprCond (VExprBinOp VBinLt n (RV.lit 32 32)) n (RV.lit 32 32)).
Definition wired u r := let a:=out (pa u) in let b:=out (pb u) in let ctl:=ctrl u in
  proper 1 (ct ctl 3) /\ proper 1 (ct ctl 4) /\ proper 1 (ct ctl 35) /\ proper 2 (amount u) /\
  proper 16 (low a) /\ proper 16 (high a) /\ ExMulMask.valid (sign16 a) /\
  input_at (id (unknown r)) (page (unknown r)) (idx (unknown r)) /\
  drives (signext r) 16 (VExprCond (test ctl 3) (ExMulMask.expr (sign16 a)) (tap_expr 16 (high a))) /\
  drives (mid r) 16 (VExprCond (test ctl 4) (op (unknown r)) (op (signext r))) /\
  drives (upper r) 16 (VExprCond (test ctl 4) (RV.lit 16 0) (op (mid r))) /\
  drives (shifted r) 32 (shift u r) /\ binary SUB (sub r) (shifted r) b /\
  binary ADD (plus r) (shifted r) b /\
  drives (answer r) 32 (VExprCond (test ctl 35) (op (sub r)) (op (plus r))) /\ atwidth (answer r) 32.
Definition selected st u c :=
  flag st (id (sel (pa u)))=false /\ flag st (id (sel (pb u)))=false /\
  ctlbit st (ctrl u) 3=false /\ ctlbit st (ctrl u) 4=false /\
  pick st 2 (amount u)=0 /\ ctlbit st (ctrl u) 35=(match c with SUB => true | _ => false end).
Lemma combine x : 0<=x<2^32 -> parts (field x 16 16) (field x 0 16) 16 16 = x.
Proof.
  intro X. apply bounded; [apply bound;lia|exact X|].
  intros i I. rewrite part_bit by lia. destruct (Z.of_nat i <? 16) eqn:Q.
  - apply Z.ltb_lt in Q. rewrite field_bit by lia. f_equal;lia.
  - apply Z.ltb_ge in Q. rewrite field_bit by lia. f_equal;lia.
Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation E := (ev d st).
Lemma bypass k t e f z : proper 1 t -> ExAluTree.signal st t = false ->
  drives k 16 (VExprCond (tap_expr 1 t) e f) ->
  (exists x, E e = Sret x) -> Select.good d st 16 f z -> Select.good d st 16 (op k) z.
Proof.
  intros T M D [x X] [Z Y]. pose proof (ExAluTree.bit_value _ _ H _ _ T M) as V.
  split;[exact Z|]. apply (Frame.compute _ _ H _ _ _ _ _ _ D).
  apply Pack.resize_same;[lia|exact Z|]. unfold ev. cbn [evalExpr]. fold (ev d st).
  rewrite V,X,Y. reflexivity.
Qed.
Theorem run u r c : Bus.routed d st -> ExAluLogic.wired u -> wired u r ->
  selected st u c -> arithmetic c=true ->
  word st (id (answer r)) = result c (val st (pa u)) (val st (pb u)).
Proof.
  intros I [P [Q _]] (S & T & U & V & L & M & X & Y & A & B & C & D & F & G & J & K)
    (N & O & Z & W & R & E0) Op.
  pose proof (ExAluLogic.read _ _ H _ P N) as RA.
  pose proof (ExAluLogic.read _ _ H _ Q O) as RB.
  pose proof (bypass _ _ _ _ _ S Z A (ex_intro _ _ (proj2 (ExMulMask.payload _ _ H _ X)))
     (good_tap _ _ H 16 _ ltac:(lia) M)) as H1.
  pose proof (bypass _ _ _ _ _ T W B (I _ _ _ Y) H1) as H2.
  pose proof (bypass _ _ _ _ _ T W C (ex_intro _ _ eq_refl) H2) as H3.
  pose proof (join_value d st 16 16 _ _ _ _ ltac:(lia) ltac:(lia) (proj2 H3)
     (proj2 (good_tap _ _ H 16 _ ltac:(lia) L))) as Z1.
  pose proof (ExMulWinner.read_word _ _ H _ 32 _ (proj1 M) RA) as Z2.
  change (pick st 16 (high (out (pa u)))) with (field (word st (id (out (pa u)))) 16 16) in Z1.
  change (pick st 16 (low (out (pa u)))) with (field (word st (id (out (pa u)))) 0 16) in Z1.
  rewrite Z2,combine in Z1 by exact (proj1 RA).
  pose proof (proj2 (good_tap _ _ H 2 _ ltac:(lia) V)) as Z3. rewrite R in Z3.
  assert (Z4:Select.good d st 32 (op (shifted r)) (val st (pa u))).
  { split;[exact (proj1 RA)|]. apply (Frame.compute _ _ H _ _ _ _ _ _ D).
    apply Pack.resize_same;[lia|exact (proj1 RA)|]. unfold ev,shift. cbn [evalExpr]. fold (ev d st).
    change (16+16) with 32 in Z1. rewrite Z1,Z3.
    set (x:=val st (pa u)).
    change (value 32 (Z.shiftl (x mod 2^32) 0) = value 32 x).
    unfold x. rewrite Z.shiftl_0_r,(Z.mod_small _ _ (proj1 RA)) by lia. reflexivity. }
  pose proof (ExAluLogic.choose _ _ H _ _ _ _ _ _ _ J U E0
     (evaluate _ _ H _ _ _ _ _ _ F Z4 RB) (evaluate _ _ H _ _ _ _ _ _ G Z4 RB)) as Z5.
  destruct c;try discriminate;exact (ExMulWinner.read_word _ _ H _ _ _ K Z5).
Qed.
End Run.
End ExAluAdd.
