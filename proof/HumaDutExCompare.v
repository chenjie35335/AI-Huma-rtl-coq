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
From Huma Require Import HumaDutExAluAdd HumaDutExAluSelect HumaDutExAluCore HumaDutUpper.
From Huma Require Import HumaDutExImmediate HumaDutArbMerge.
From Huma Require Import HumaDutNpcNextCond HumaDutSeqCompare HumaDutReadTree.
Module ExCompare.
Import ExAluLogic StatusBits ExAluTree ExAluSelect ExMulMask.
Definition answer (s:bool) x y := Z.b2z (if s then SeqCompare.signed x <? SeqCompare.signed y else x <? y).
Definition command (s:bool) := if s then 2^32 else 2^31.
Definition chosen st m :=
 triggered st (adder m)=false /\ triggered st (compare m)=true /\
 triggered st (logical_arm m)=false /\ Forall (fun a=>triggered st a=false) (others m) /\
 signal st (wordsel m)=false.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma selected_bits m u a w c : wired m u a w -> flag st (id a)=false -> word st (id (ctrl u))=command c ->
  chosen st m.
Proof.
  intros (D & A & B & C & T) Y X.
  pose proof (derived d st H _ _ _ _ _ B) as P. pose proof (derived d st H _ _ _ _ _ C) as Q.
  unfold chosen,triggered,wordsel. rewrite A,P,Q,D.
  split;[exact Y|]. rewrite X.
  split;[destruct c;reflexivity|]. split;[destruct c;reflexivity|].
  split.
  - change (Forall (fun e => signal st (enable e)=false) (others m)).
    rewrite <- (Forall_map enable (fun t => signal st t=false)).
    destruct (map enable (others m)) as [|mm [|sh [|be [|pk [|un [|cl [|q tl]]]]]]];try contradiction.
    destruct T as (-> & -> & -> & E & F & G).
    pose proof (derived d st H _ _ _ _ _ E) as J. pose proof (derived d st H _ _ _ _ _ F) as K.
    pose proof (derived d st H _ _ _ _ _ G) as L. rewrite X in J,K,L.
    repeat constructor;try (rewrite J || rewrite K || rewrite L); try (destruct c;reflexivity).
    all: unfold signal,pick,ct,ReadZero.t;cbn [offset key];rewrite X;destruct c;reflexivity.
  - unfold signal,pick,ReadZero.t;cbn [offset key];rewrite X;destruct c;reflexivity.
Qed.
Lemma run m : ExAluTree.wired m -> chosen st m ->
 word st (id (bus m))=ExMulMask.data st (packet_in (compare m)).
Proof.
 intros (V & [C D] & L & T & S & W & Q & Z) (A & B & F & I & U).
 pose proof (ArbMerge.pair _ _ H _ _ _ _ _ D (mask _ _ H _ _ V A) (mask _ _ H _ _ C B)) as R.
 cbn beta iota in R. rewrite Z.lor_0_r in R.
 pose proof (ExAluTree.ignore _ _ H _ _ _ L F R) as J.
 destruct (ExAluTree.tail _ _ H _ _ _ _ T I J) as [N E].
 pose proof (proj2 (ExMulMask.payload _ _ H _ S)) as X.
 pose proof (ExAluTree.bit_value _ _ H _ _ W U) as Y.
 apply (ExMulWinner.read_word _ _ H _ _ _ Q). split;[exact N|].
 apply (Frame.compute _ _ H _ _ _ _ _ _ Z). apply Pack.resize_same;[lia|exact N|].
 unfold ev. cbn [evalExpr]. fold (ev d st). rewrite E,X,Y. reflexivity.
Qed.
End Circuit.
Record pins:=Pins {eqp:link; lt:link; ltu:link; out1:link}.
Definition bits m u p :=
 let x:=op (out (pa u)) in let y:=op (out (pb u)) in
 drives (eqp p) 1 (VExprBinOp VBinEq x y) /\
 drives (lt p) 1 (VExprBinOp VBinLt (Select.sign x) (Select.sign y)) /\
 drives (ltu p) 1 (VExprBinOp VBinLt x y) /\
 proper 1 (ct (ctrl u) 32) /\
 drives (out1 p) 1 (VExprCond (test (ctrl u) 32) (op (lt p)) (op (ltu p))) /\
 packet_in (compare m)=Cat (Lit 31 0) (Pin 1 (plain (out1 p) 1)).
Definition issued st u a c x y :=
 flag st (id a)=false /\ word st (id (ctrl u))=command c /\
 flag st (id (sel (pa u)))=false /\ val st (pa u)=x /\ ExImmediate.operand st (pb u)=y.
Lemma driven d st m u r a w p c x y : observed d st -> Bus.routed d st ->
 ExAluCore.wired m u r -> ExAluSelect.wired m u a w -> bits m u p ->
 issued st u a c x y -> word st (id (bus m))=answer c x y.
Proof.
 intros H I (M & (P & Q & _) & _) V (E & J & K & T & D & B) (F & Z & O & <- & <-).
 rewrite (run _ _ H _ M (selected_bits _ _ H _ _ _ _ _ V F Z)),B.
 pose proof (ExAluLogic.read _ _ H _ P O) as A.
 pose proof (ExImmediate.read _ _ H _ Q) as Y.
 set (x:=val st (pa u)) in *. set (y:=ExImmediate.operand st (pb u)) in *.
 destruct (NpcNextCond.compare _ _ H _ _ x y _ _ _ _ _ _ _ _ _ E J K A Y) as [_ [S0 U]].
 assert (R:signal st (ct (ctrl u) 32)=c).
 { unfold signal,ct,pick,ReadZero.t. cbn [key offset]. rewrite Z. destruct c;reflexivity. }
 pose proof (ExAluTree.bit_value _ _ H _ _ T R) as W.
 assert (G:PhysicalGuard.read d st (id (out1 p))
   (if c then SeqCompare.signed x <? SeqCompare.signed y else x <? y)).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ D).
   unfold ev,test,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in W.
   unfold PhysicalGuard.read in S0,U. rewrite W,S0,U.
   destruct c,(SeqCompare.signed x <? SeqCompare.signed y),(x <? y);reflexivity. }
 change (parts 0 (word st (id (out1 p))) 31 1 = answer c x y).
 unfold word at 1. rewrite (proj2 (PhysicalGuard.field _ _ _ _ G)).
 unfold answer. destruct (if c then SeqCompare.signed x <? SeqCompare.signed y else x <? y);reflexivity.
Qed.
End ExCompare.
