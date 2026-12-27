From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutPack HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutExAluLogic HumaDutExMulWinner.
From Huma Require Import HumaDutExAluDecodeBus HumaDutPipelineImmediateEval
 HumaDutExAluDecoder0 HumaDutExAluDecoder1 HumaDutExAluDecoder2 HumaDutExAluDecoder3 HumaDutExAluDecoder4 HumaDutExAluDecoder5.
Module PipelineImmediateControl.
Import ExAluDecodeBus PipelineImmediateEval ExAluLogic.
Definition table q:=forall m, eval m (is_add q)=Some true /\ eval m (add q)=Some (adder m) /\ command m (signals q)=Some (ctrlword m).
Lemma table0:table ExAluDecoder0.circuit.
Proof. intro m;destruct m;try destruct c;vm_compute;repeat constructor. Qed.
Lemma table1:table ExAluDecoder1.circuit.
Proof. intro m;destruct m;try destruct c;vm_compute;repeat constructor. Qed.
Lemma table2:table ExAluDecoder2.circuit.
Proof. intro m;destruct m;try destruct c;vm_compute;repeat constructor. Qed.
Lemma table3:table ExAluDecoder3.circuit.
Proof. intro m;destruct m;try destruct c;vm_compute;repeat constructor. Qed.
Lemma table4:table ExAluDecoder4.circuit.
Proof. intro m;destruct m;try destruct c;vm_compute;repeat constructor. Qed.
Lemma table5:table ExAluDecoder5.circuit.
Proof. intro m;destruct m;try destruct c;vm_compute;repeat constructor. Qed.
Lemma decode d st u a q m :
  observed d st -> connected u a q -> table q -> args m st (inputs q) ->
  flag st (id a)=adder m /\ word st (id (ctrl u))=ctrlword m /\ flag st (id (sel (pb u)))=immediate m.
Proof.
  intros H (F & I & X & Y & G & N & B & T & C & V) R P. destruct (R m) as [S [A W]].
  destruct (evaluate m _ _ H _ F P _ I) as (x & U & L). rewrite (L _ S) in U.
  destruct (evaluate m _ _ H _ F P _ X) as (y & J & M). rewrite (M _ A) in J.
  destruct (evaluate m _ _ H _ F P _ Y) as (z & K & _).
  destruct (encoded m _ _ H _ F P _ G _ W) as [Q E]. rewrite N in Q,E.
  split.
  - apply (ReadRoute.bit_value d st).
    apply (Frame.compute _ _ H _ _ _ _ _ _ B).
    unfold ev,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st). rewrite U,J,K. destruct m;reflexivity.
  - split.
    + apply (ExMulWinner.read_word _ _ H _ _ _ T). split;[exact Q|].
      apply (Frame.compute _ _ H _ _ _ _ _ _ C). apply Pack.resize_same;[lia|exact Q|].
      unfold ev. cbn [evalExpr]. fold (ev d st). rewrite U,E. reflexivity.
    + rewrite V. unfold flag. rewrite (proj1 (proj2 (proj2 (proj2 P)))). destruct (immediate m);reflexivity.
Qed.
End PipelineImmediateControl.
