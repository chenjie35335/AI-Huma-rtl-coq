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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWalkNextIqArray.
Import MatchFtqBus WalkIq.
From Huma Require Import HumaDutWalkNextIqMask HumaDutStqPack.
From Huma Require Import HumaDutWalkNextIqRead HumaDutArbBus HumaDutLoadCore HumaDutStqWrite HumaDutWalkNextIqFlat.
Import ArbBus LoadLogic.
From Huma Require Import HumaDutNpcDeepJalIqFields HumaDutNpcDeepFormats HumaDutNpcNextDirect HumaDutStatusBits HumaDutNpcNextField
 HumaDutArb HumaDutArbGate HumaDutNpcDeepIqBranch HumaDutNpc HumaDutCsrIrq HumaDutExMulMask.
Import ReadZero NpcDeepJalIqFields.
From Huma Require Import HumaDutNpcDeepJalIqPins HumaDutWbRobMask.
Import NpcDeepJalIqPins.
From Huma Require Import HumaDutNpcDeepJalIqCircuit.
Import NpcDeepJalIqCircuit.
Module NpcDeepJalIqNop.
Definition live l:= L (nth (Z.to_nat l) [160136;160146;160157;160170;160180;160191;160202;160213] 0) 485 (Z.to_nat (12+3*l)).
Definition data_word l:= L (nth (Z.to_nat l) [160138;160148;160159;160172;160183;160193;160204;160216] 0) 503 (Z.to_nat (610+l)).
Lemma circuit l:0<=l<8 ->
 drives (live l) 1 (la (op (en (path l))) (node 160212)) /\ atwidth (data_word l) 32 /\
 drives (pin (inst l)) 32 (VExprCond (op (live l)) (op (data_word l)) (RV.lit 32 19)).
Proof.
 intro B. replace l with (Z.of_nat (Z.to_nat l)) by lia. remember (Z.to_nat l) as i.
 do 8 (destruct i;[vm_compute;repeat split;reflexivity|]);lia.
Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma nop l:0<=l<8 -> raw st l<>19 -> NpcDeepJalIqPins.active st l /\ flag st 160212=true.
Proof.
 intros B V. destruct (circuit _ B) as (G&D&T).
 pose proof (tap_bit d st H _ _ _ (proj1 (taps _ B))) as A.
 pose proof (tap_bit d st H 160212 483 719 ltac:(vm_compute;auto)) as N.
 pose proof (ReadZero.logical d st H _ _ _ (flag st (id (en (path l)))) (flag st 160212) G A N) as J.
 pose proof (MatchFtqBus.same d st _ _ _ (LoadLogic.mux d st H _ _ _ _ _ _ _
   (flag st (id (en (path l))) && flag st 160212) _ 19 T ltac:(lia) J
   (PhysicalPc.get d st H _ _ _ _ D) ltac:(split;[lia|reflexivity]))) as P.
 unfold NpcDeepJalIqPins.active. apply andb_true_iff.
 destruct (flag st (id (en (path l))) && flag st 160212);[reflexivity|exfalso;exact (V P)].
Qed.
Theorem active l:0<=l<8 -> raw st l mod 128=111 -> NpcDeepJalIqPins.active st l.
Proof.
 intros B J. apply (proj1 (nop _ B ltac:(intro E;rewrite E in J;discriminate))).
Qed.
End Run.
End NpcDeepJalIqNop.
