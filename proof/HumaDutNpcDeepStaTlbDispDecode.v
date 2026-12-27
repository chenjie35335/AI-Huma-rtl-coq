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

Import LoadLogic.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutStatusBits.
From Huma Require Import HumaDutNpcDeepFormats HumaDutNpcDeepVector HumaDutStqFastTypeTree
 HumaDutStqFastTypePins HumaDutMatchFtqLogic.
From Huma Require Import HumaDutNpcDeepDecode.
From Huma Require Import HumaDutNpcNextDirect HumaDutPipelineImmediateDecode.
Module NpcDeepStaTlbDispDecode.

Import NpcDeepDecode.
Import ReadZero ArbBus NpcDeepFormats NpcDeepVector.

Import NpcNextDirect.
Definition low x:=parts (StatusBits.field x 25 7) (StatusBits.field x 7 5) 7 5.
Definition displacement x:=parts (ext 20 (StatusBits.field x 31 1)) (low x) 20 12.
Lemma format st q:val st (fmt4 q)=displacement (insn st q).
Proof.
 normalize fmt4. unfold displacement,low. set (x:=insn st q).
 set (s:=StatusBits.field x 31 1). pose proof (sign x) as S. fold s in S.
 set (u:=parts (StatusBits.field x 25 7) (StatusBits.field x 7 5) 7 5).
 assert (U:0<=u<2^12) by (unfold u;exact (ArbBus.range _ _ 7 5 ltac:(lia) ltac:(lia))).
 replace 20 with (6+(8+(4+2))) by reflexivity.
 rewrite <- (append 6 (8+(4+2)) 12 s u ltac:(lia) ltac:(lia) ltac:(lia) S U),
    <- (append 8 (4+2) 12 s u ltac:(lia) ltac:(lia) ltac:(lia) S U),
    <- (append 4 2 12 s u ltac:(lia) ltac:(lia) ltac:(lia) S U).
 assert (s=0 \/ s=1) as [->| ->] by lia;reflexivity.
Qed.
Lemma wires i : (i<8)%nat ->
 let v:=StqFastTypeTree.bits (StqFastTypePins.port i) in exact_at v 35=true /\ eval_at v 35=observe 835600.
Proof. intro I. do 8 (destruct i;[vm_compute;split;reflexivity|]);lia. Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma decode p v q f : circuit p v q f -> atwidth q 43 -> atwidth v 22 ->
  observe (word st (id v))=observe 835600 -> PhysicalGuard.read d st (id f) true ->
  word st (id (imm p))=displacement (insn st q).
Proof.
  intros (A & B & C & D & E & F & G0 & P & R & S & T & U & V & Y) W Z0 Obs X.
  destruct (shapes _ W) as (A0 & B0 & C0 & D0 & E0 & F0 & G1).
  pose proof (NpcDeepDecode.masked _ _ H _ _ _ _ _ A (evaluate _ _ _ H A0) (PipelineImmediateDecode.selected_value _ _ H _ _ 0 Z0 Obs ltac:(lia))) as M0.
  pose proof (NpcDeepDecode.masked _ _ H _ _ _ _ _ B (evaluate _ _ _ H B0) (PipelineImmediateDecode.selected_value _ _ H _ _ 1 Z0 Obs ltac:(lia))) as M1.
  pose proof (NpcDeepDecode.masked _ _ H _ _ _ _ _ C (evaluate _ _ _ H C0) (PipelineImmediateDecode.selected_value _ _ H _ _ 2 Z0 Obs ltac:(lia))) as M2.
  pose proof (NpcDeepDecode.masked _ _ H _ _ _ _ _ D (evaluate _ _ _ H D0) (PipelineImmediateDecode.selected_value _ _ H _ _ 3 Z0 Obs ltac:(lia))) as M3.
  pose proof (NpcDeepDecode.masked _ _ H _ _ _ _ _ E (evaluate _ _ _ H E0) (PipelineImmediateDecode.selected_value _ _ H _ _ 4 Z0 Obs ltac:(lia))) as M4.
  pose proof (NpcDeepDecode.masked _ _ H _ _ _ _ _ F (evaluate _ _ _ H F0) (PipelineImmediateDecode.selected_value _ _ H _ _ 5 Z0 Obs ltac:(lia))) as M5.
  pose proof (NpcDeepDecode.masked _ _ H _ _ _ _ _ G0 (evaluate _ _ _ H G1) (PipelineImmediateDecode.selected_value _ _ H _ _ 6 Z0 Obs ltac:(lia))) as M6.
  pose proof (merge _ _ H _ _ _ _ _ P M0 M1) as N1.
  pose proof (merge _ _ H _ _ _ _ _ R N1 M2) as N2.
  pose proof (merge _ _ H _ _ _ _ _ S N2 M3) as N3.
  pose proof (merge _ _ H _ _ _ _ _ T N3 M4) as N4.
  pose proof (merge _ _ H _ _ _ _ _ U N4 M5) as N5.
  pose proof (merge _ _ H _ _ _ _ _ V N5 M6) as N6.
  rewrite (MatchFtqBus.same d st _ _ _ (NpcDeepDecode.masked _ _ H _ _ _ _ true Y N6 X)).

  change ((Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor 0 0) 0) 0) (val st (fmt4 q))) 0) 0)=displacement (insn st q)).
  rewrite ?Z.lor_0_l,?Z.lor_0_r. apply format.
Qed.
End Run.
End NpcDeepStaTlbDispDecode.
