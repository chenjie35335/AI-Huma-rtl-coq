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
From Huma Require Import HumaDutExMulMask HumaDutExMulWinner HumaDutExMulResult HumaDutStatusBits.
Module ExAluWinner.
Import ExMulMask ExMulResult StatusBits.
Definition packet193 v x tag we a b c d :=
  parts (parts (parts v x 1 32) (parts 0 tag 7 7) 33 14)
    (parts (parts (parts (parts we a 1 32) b 33 12) c 45 46) d 91 55) 47 146.
Definition fields q x tag we :=
  field q 160 32=x /\ field q 146 7=tag /\ field q 145 1=we.
Lemma project v x tag we a b c d : 0<=x<2^32 -> 0<=tag<2^7 -> 0<=we<2^1 ->
  fields (packet193 v x tag we a b c d) x tag we.
Proof.
  intros X T W. unfold fields,packet193. repeat split;apply field_ext;try lia;intros i I;
    repeat (rewrite part_bit by lia;
      match goal with |- context [ ?a <? ?b ] => destruct (a <? b) eqn:D;
        [apply Z.ltb_lt in D|apply Z.ltb_ge in D];try lia;clear D end); f_equal;lia.
Qed.
Definition fmt v x tag we a b c d :=
  Cat (Cat (Cat v x) (Cat (Lit 7 0) tag))
    (Cat (Cat (Cat (Cat we a) b) c) d).
Lemma split_fields st v x tag we a b c d :
  width v=1 -> width x=32 -> width tag=7 -> width we=1 ->
  width a=32 -> width b=12 -> width c=46 -> width d=55 ->
  0<=data st x<2^32 -> 0<=data st tag<2^7 -> 0<=data st we<2^1 ->
  fields (data st (fmt v x tag we a b c d)) (data st x) (data st tag) (data st we).
Proof.
  intros V X T W A B C D. cbn [fmt data width]. rewrite V,X,T,W,A,B,C,D.
  apply project.
Qed.
Definition gate v n s k :=
  atwidth v 1 /\ drives n 1 (VExprUniOp VUniNeg (RV.resize 1 (op v))) /\
  drives s 1 (VExprBinOp VBinAdd (op n) (RV.lit 1 1)) /\
  drives k 1 (VExprBinOp VBinBAnd (op v) (op s)).
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma permit v n s k : gate v n s k -> flag st (id v)=true -> PhysicalGuard.read d st (id k) true.
Proof.
  intros (V & N & S & K) X. pose proof (tap_bit _ _ H _ _ _ V) as P. rewrite X in P.
  pose proof (gate_neg _ _ H _ _ _ _ _ N P) as Y.
  assert (B:PhysicalGuard.read d st (id s) true).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ S).
    unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr]. unfold PhysicalGuard.read in Y. rewrite Y. reflexivity. }
  exact (gate_and _ _ H _ _ _ _ _ _ _ K P B).
Qed.
Lemma winner v n s k q f : gate v n s k -> atwidth q 193 ->
  stage 193 mask193 q f (op k) -> flag st (id v)=true -> word st (id q) = data st f.
Proof.
  intros T W F M. exact (ExMulWinner.read_word _ _ H _ _ _ W
    (masked _ _ H 193 _ _ _ _ true ltac:(lia) (expand193 d st) F (permit _ _ _ _ T M))).
Qed.
End Run.
End ExAluWinner.
