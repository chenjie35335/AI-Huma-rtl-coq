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
From Huma Require Import HumaDutFrame HumaDutStore.
Import Frame NativeStore.
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutLoadCore.

Import LoadLogic.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutNpcNextIndirect HumaDutStatusBits.
From Huma Require Import HumaDutNpcDeepFormats HumaDutNpcDeepVector HumaDutStqFastTypeTree
 HumaDutStqFastTypePins HumaDutGprPositiveBit HumaDutMatchFtqLogic.
From Huma Require Import HumaDutNpcDeepDecode HumaDutUpper.
Module PipelineImmediateDecode.
Import NpcDeepDecode.
Import ReadZero ArbBus NpcDeepFormats NpcDeepVector.
Definition legal k := k=19 \/ k=23 \/ k=55.
Definition ctrl k := if k=?19 then 495620 else if k=?23 then 472065 else 497153.
Lemma wires i k : (i<8)%nat -> legal k ->
 let v:=StqFastTypeTree.bits (StqFastTypePins.port i) in exact_at v k=true /\ eval_at v k=observe (ctrl k).
Proof. intros I [->|[->| ->]];do 8 (destruct i;[vm_compute;split;reflexivity|]);lia. Qed.
Lemma upper st q : val st (fmt0 q)=Upper.uimm (insn st q).
Proof. normalize fmt0. unfold Upper.uimm,StatusBits.field. unfold parts. rewrite Z.shiftl_mul_pow2,Z.mod_0_l,Z.lor_0_r,Z.mod_small by first [exact (bitSlice_bounds 12 32 _)|lia]. reflexivity. Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma selected_value v k i : atwidth v 22 -> observe (word st (id v))=observe k ->
  0<=i<7 \/ i=10 \/ i=13 \/ 17<=i<22 ->
  ev d st (tap_expr 1 (t v 22 i))=value 1 (Z.b2z (Z.testbit k i)).
Proof.
  intros W E I. apply (GprPositiveBit.tap _ _ H v 22 i _ W ltac:(lia) ltac:(lia)).
  assert (M:Z.testbit 4189951 i=true).
  { assert (R: i=Z.of_nat (Z.to_nat i)) by lia. rewrite R. remember (Z.to_nat i) as n.
    do 22 (destruct n;[first [reflexivity|lia]|]);lia. }
  apply (f_equal (fun x=>Z.testbit x i)) in E. cbv beta in E. unfold observe in E.
  rewrite !Z.land_spec,M,!andb_true_r in E. exact E.
Qed.
Lemma selected v k i : atwidth v 22 -> observe (word st (id v))=observe (ctrl k) ->
  0<=i<7 \/ i=10 \/ i=13 \/ 17<=i<22 ->
  ev d st (tap_expr 1 (t v 22 i))=value 1 (Z.b2z (Z.testbit (ctrl k) i)).
Proof. exact (selected_value v (ctrl k) i). Qed.
Definition immediate k q :=
  if k=?19 then NpcNextIndirect.immediate (insn st q) else Upper.uimm (insn st q).
Lemma decode p v q f k : circuit p v q f -> atwidth q 43 -> atwidth v 22 ->
  observe (word st (id v))=observe (ctrl k) -> legal k -> PhysicalGuard.read d st (id f) true ->
  word st (id (imm p))=immediate k q.
Proof.
  intros (A & B & C & D & E & F & G0 & P & R & S & T & U & V & Y) W Z0 Obs K X.
  destruct (shapes _ W) as (A0 & B0 & C0 & D0 & E0 & F0 & G1).
  pose proof (NpcDeepDecode.masked _ _ H _ _ _ _ _ A (evaluate _ _ _ H A0) (selected _ _ 0 Z0 Obs ltac:(lia))) as M0.
  pose proof (NpcDeepDecode.masked _ _ H _ _ _ _ _ B (evaluate _ _ _ H B0) (selected _ _ 1 Z0 Obs ltac:(lia))) as M1.
  pose proof (NpcDeepDecode.masked _ _ H _ _ _ _ _ C (evaluate _ _ _ H C0) (selected _ _ 2 Z0 Obs ltac:(lia))) as M2.
  pose proof (NpcDeepDecode.masked _ _ H _ _ _ _ _ D (evaluate _ _ _ H D0) (selected _ _ 3 Z0 Obs ltac:(lia))) as M3.
  pose proof (NpcDeepDecode.masked _ _ H _ _ _ _ _ E (evaluate _ _ _ H E0) (selected _ _ 4 Z0 Obs ltac:(lia))) as M4.
  pose proof (NpcDeepDecode.masked _ _ H _ _ _ _ _ F (evaluate _ _ _ H F0) (selected _ _ 5 Z0 Obs ltac:(lia))) as M5.
  pose proof (NpcDeepDecode.masked _ _ H _ _ _ _ _ G0 (evaluate _ _ _ H G1) (selected _ _ 6 Z0 Obs ltac:(lia))) as M6.
  pose proof (merge _ _ H _ _ _ _ _ P M0 M1) as N1.
  pose proof (merge _ _ H _ _ _ _ _ R N1 M2) as N2.
  pose proof (merge _ _ H _ _ _ _ _ S N2 M3) as N3.
  pose proof (merge _ _ H _ _ _ _ _ T N3 M4) as N4.
  pose proof (merge _ _ H _ _ _ _ _ U N4 M5) as N5.
  pose proof (merge _ _ H _ _ _ _ _ V N5 M6) as N6.
  rewrite (MatchFtqBus.same d st _ _ _ (NpcDeepDecode.masked _ _ H _ _ _ _ true Y N6 X)).
  destruct K as [->|[->| ->]].
  - change ((Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor 0 0) (val st (fmt2 q))) 0) 0) 0) 0) = NpcNextIndirect.immediate (insn st q)).
    rewrite ?Z.lor_0_l,?Z.lor_0_r. apply NpcDeepFormats.indirect.
  - change ((Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (val st (fmt0 q)) 0) 0) 0) 0) 0) 0) = Upper.uimm (insn st q)).
    rewrite ?Z.lor_0_r. apply upper.
  - change ((Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (val st (fmt0 q)) 0) 0) 0) 0) 0) 0) = Upper.uimm (insn st q)).
    rewrite ?Z.lor_0_r. apply upper.
Qed.
End Run.
End PipelineImmediateDecode.
