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
From Huma Require Import HumaDutShiftInput HumaDutShiftRun HumaDutShiftPack HumaDutShiftLane HumaDutShiftRef.
Module ShiftTree.
Import ShiftInput.
Import ExAluLogic StatusBits ExAluTree ExAluSelect ExMulMask.
Definition chosen st m :=
 triggered st (adder m)=false /\ triggered st (compare m)=false /\
 triggered st (logical_arm m)=false /\ map (signal st) (map enable (others m))=[false;true;false;false;false;false] /\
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
  - destruct (map enable (others m)) as [|mm [|sh [|be [|pk [|un [|cl [|q tl]]]]]]];try contradiction.
    destruct T as (-> & -> & -> & E & F & G).
    pose proof (derived d st H _ _ _ _ _ E) as J. pose proof (derived d st H _ _ _ _ _ F) as K.
    pose proof (derived d st H _ _ _ _ _ G) as L. rewrite X in J,K,L.
    cbn [map]. rewrite J,K,L.
    unfold signal,pick,ct,ReadZero.t;cbn [offset key];rewrite X;destruct c;reflexivity.
  - unfold signal,pick,ReadZero.t;cbn [offset key];rewrite X;destruct c;reflexivity.
Qed.
Definition pick_arm m:=nth 1 (others m) (adder m).
Lemma run m : ExAluTree.wired m -> chosen st m ->
 word st (id (bus m))=ExMulMask.data st (packet_in (pick_arm m)).
Proof.
 intros (V & C & L & T & S & W & Q & Z) (A & B & F & I & U).
 pose proof (ExAluTree.ignore _ _ H _ _ _ C B (mask _ _ H _ _ V A)) as R.
 pose proof (ExAluTree.ignore _ _ H _ _ _ L F R) as J.
 unfold pick_arm. destruct (others m) as [|mm [|sh tl]];try discriminate.
 cbn [map] in I. injection I as M YY G.
 destruct T as [M0 [[V1 D] T]].
 pose proof (ExAluTree.ignore _ _ H _ _ _ M0 M J) as P.
 pose proof (ArbMerge.pair _ _ H _ _ _ _ _ D P (mask _ _ H _ _ V1 YY)) as H1.
 cbn beta iota in H1. rewrite Z.lor_0_r in H1.
 assert (Fg:Forall (fun e=>triggered st e=false) tl).
 { unfold triggered. rewrite <- (Forall_map enable (fun t=>signal st t=false)).
   rewrite <- (Forall_map (signal st) (fun x=>x=false)). rewrite G. repeat constructor. }
 destruct (ExAluTree.tail _ _ H _ _ _ _ T Fg H1) as [N E].
 pose proof (proj2 (ExMulMask.payload _ _ H _ S)) as X.
 pose proof (ExAluTree.bit_value _ _ H _ _ W U) as Y.
 apply (ExMulWinner.read_word _ _ H _ _ _ Q). split;[exact N|].
 apply (Frame.compute _ _ H _ _ _ _ _ _ Z). apply Pack.resize_same;[lia|exact N|].
 unfold ev. cbn [evalExpr]. fold (ev d st). rewrite E,X,Y. reflexivity.
Qed.
End Circuit.
Definition issued st u a c x n :=
 flag st (id a)=false /\ word st (id (ctrl u))=command c /\
 flag st (id (sel (pa u)))=false /\ val st (pa u)=x /\
 StatusBits.field (ExImmediate.operand st (pb u)) 0 5=n.
Lemma driven d st m u r a w p c x n : observed d st -> Bus.routed d st ->
 ExAluCore.wired m u r -> ExAluSelect.wired m u a w -> ShiftLane.wired u r p ->
 packet_in (pick_arm m)=ShiftPack.bank (ShiftLane.after p) ->
 issued st u a c x n -> word st (id (bus m))=ShiftRef.result c x n.
Proof.
 intros H I (M & U & R & _) V W B (F & Z & O & <- & <-).
 rewrite (run _ _ H _ M (selected_bits _ _ H _ _ _ _ _ V F Z)),B.
 rewrite (ShiftRun.run _ _ _ _ _ _ H I U R W Z).
 unfold ExImmediate.operand. rewrite O. reflexivity.
Qed.
End ShiftTree.
