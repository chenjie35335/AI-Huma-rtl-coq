From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import Frame.
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutLoadCore.

From Huma Require Import HumaDutReadZero.
Import ReadZero.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutStqDataMerge.
Import StqDataMerge.

From Huma Require Import HumaDutWbRob HumaDutWbRobPacket.
Import LoadLogic.
From Huma Require Import HumaDutStqFastGate HumaDutExAluPath0 HumaDutExAluPath1 HumaDutExAluPath2
 HumaDutExAluPath3 HumaDutExAluPath4 HumaDutExAluPath5.
From Huma Require Import HumaDutStqFastTypeQBFwdGate HumaDutStqFastTypeQBFwdLong.
Module StqFastTypeQBFwdSend.
Import StqFastGate.

Import StqFastTypeQBFwdGate.
Definition valid st w :=
 flag st (ReadZero.id (WbRob.live w))=true /\ pick st 1 (WbRob.slot w 145)=1.
Lemma transmit d st w l r : observed d st -> In (w,(l,r)) WbRob.mapping ->
 WbRobPacket.allowed st w=true -> valid st w -> WbRobPacket.sent st w=true.
Proof.
 intros H M A [V T].
 destruct (WbRob.wiring _ _ _ M) as (_ & _ & R & U & C & _).
 pose proof (tap_bit d st H _ _ _ R) as X.
 assert (G : PhysicalGuard.read d st (ReadZero.id (WbRob.unblocked w)) true).
 { apply (Frame.compute d st H _ _ _ _ _ _ U). reflexivity. }
 unfold WbRobPacket.sent,WbRob.enabled,WbRobPacket.writes.
 rewrite (ReadRoute.bit_value _ _ _ _
   (gate_and _ _ H _ _ _ _ _ _ _ C X G)),A,V,T. reflexivity.
Qed.
Definition win i:=nth i WbRob.winners
 (WbRob.Winner (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0)).
Lemma valid16 d st a : observed d st -> StqDataMerge.hit st a (feed 16)=true ->
 valid st (win 0).
Proof.
 intros H G. destruct (grant16 _ _ _ H G) as [A T].
 destruct (path5 _ _ H A) as (_ & _ & W).
 exact (conj A (eq_trans W T)).
Qed.
Lemma valid17 d st a : observed d st -> StqDataMerge.hit st a (feed 17)=true ->
 valid st (win 1).
Proof.
 intros H G. destruct (grant17 _ _ _ H G) as [A T].
 destruct (path4 _ _ H A) as (_ & _ & W).
 exact (conj A (eq_trans W T)).
Qed.
Lemma valid18 d st a : observed d st -> StqDataMerge.hit st a (feed 18)=true ->
 flag st 56890=false -> valid st (win 2).
Proof.
 intros H G B. destruct (grant18 _ _ _ H G) as [A T].
 destruct (path3 _ _ H A B) as (_ & _ & W & U).
 exact (conj (ReadRoute.bit_value _ _ _ _ U) (eq_trans W T)).
Qed.
Lemma valid19 d st a : observed d st -> StqDataMerge.hit st a (feed 19)=true ->
 valid st (win 2).
Proof.
 intros H G. exact (StqFastTypeQBFwdLong.div1 _ _ H _ G).
Qed.
Lemma valid20 d st a : observed d st -> StqDataMerge.hit st a (feed 20)=true ->
 flag st 56756=false -> valid st (win 3).
Proof.
 intros H G B. destruct (grant20 _ _ _ H G) as [A T].
 destruct (path2 _ _ H A B) as (_ & _ & W & U).
 exact (conj (ReadRoute.bit_value _ _ _ _ U) (eq_trans W T)).
Qed.
Lemma valid21 d st a : observed d st -> StqDataMerge.hit st a (feed 21)=true ->
 valid st (win 3).
Proof.
 intros H G. exact (StqFastTypeQBFwdLong.mul2 _ _ H _ G).
Qed.
Lemma valid22 d st a : observed d st -> StqDataMerge.hit st a (feed 22)=true ->
 flag st 56811=false -> valid st (win 4).
Proof.
 intros H G B. destruct (grant22 _ _ _ H G) as [A T].
 destruct (path1 _ _ H A B) as (_ & _ & W & U).
 exact (conj (ReadRoute.bit_value _ _ _ _ U) (eq_trans W T)).
Qed.
Lemma valid23 d st a : observed d st -> StqDataMerge.hit st a (feed 23)=true ->
 valid st (win 4).
Proof.
 intros H G. exact (StqFastTypeQBFwdLong.div0 _ _ H _ G).
Qed.
Lemma valid25 d st a : observed d st -> StqDataMerge.hit st a (feed 25)=true ->
 flag st 56672=false -> valid st (win 5).
Proof.
 intros H G B. destruct (grant25 _ _ _ H G) as [A T].
 destruct (path0 _ _ H A B) as (_ & _ & W & U).
 exact (conj (ReadRoute.bit_value _ _ _ _ U) (eq_trans W T)).
Qed.
Lemma valid26 d st a : observed d st -> StqDataMerge.hit st a (feed 26)=true ->
 valid st (win 5).
Proof.
 intros H G. exact (StqFastTypeQBFwdLong.mul0 _ _ H _ G).
Qed.
End StqFastTypeQBFwdSend.
