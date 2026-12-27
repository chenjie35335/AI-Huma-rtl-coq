From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
Import StqUpdate StqWrite StqTrace.
From Huma Require Import HumaDutStqDataRows HumaDutStqDataMux HumaDutStqDataHit.
Import StqDataRows StqDataMux StqDataHit.
Module StqDataSource.
Record execution := Exec {
  packet_id:source; pending:pin; clear:pin; killed:pin; survives:pin;
  rmw:pin; result_id:pin; rs2_id:pin }.
Definition ex0 := Exec src0 (Pin 236528 849 556) (Pin 53078 295 54)
  (Pin 53077 106 10) (Pin 53080 110 392) (Pin 236514 849 542)
  (Pin 324599 104 602) (Pin 236525 849 553).
Definition ex1 := Exec src1 (Pin 236557 849 585) (Pin 53099 295 55)
  (Pin 53098 106 11) (Pin 53101 110 393) (Pin 236543 849 571)
  (Pin 324580 104 603) (Pin 236554 849 582).
Definition ex2 := Exec src2 (Pin 236615 849 643) (Pin 53120 295 56)
  (Pin 53119 106 12) (Pin 53122 110 394) (Pin 236601 849 629)
  (Pin 324555 104 604) (Pin 236612 849 640).
Definition cert e :=
  let p := packet_id e in
  at_pin (pending e) 1 /\ at_pin (killed e) 1 /\ at_pin (rmw e) 1 /\
  at_pin (result_id e) 32 /\ at_pin (rs2_id e) 32 /\
  drives (clear e) 1 (VExprBinOp VBinLAnd (ref (pending e)) (node 53168)) /\
  drives (survives e) 1 (VExprUniOp VUniNot (ref (killed e))) /\
  drives (valid_id p) 1 (VExprBinOp VBinLAnd (ref (clear e)) (ref (survives e))) /\
  drives (operand_id p) 32 (VExprCond (ref (rmw e)) (ref (result_id e)) (ref (rs2_id e))).
Lemma checked : cert ex0 /\ cert ex1 /\ cert ex2 /\
  drives (Pin 53168 288 67) 1 (VExprUniOp VUniNot (node 89879)).
Proof. vm_compute. repeat constructor. Qed.
Definition valid st e := flag_of st (pending e) && negb (flush st) && negb (flag_of st (killed e)).
Definition operand st e :=
  if flag_of st (rmw e) then word st (id (result_id e)) else word st (id (rs2_id e)).
Definition send st e :=
  let p := packet_id e in
  Std (valid st e) (word st (id (slot_id p))) (word st (id (rob_id p)))
    (flag_of st (phase_id p)) (operand st e).
Definition issued st := [send st ex0;send st ex1;send st ex2].
Definition effect st q :=
  if flag_of st (alloc (port_at q)) then Some 0
  else sd_port q (rob st q) (phase st q) (issued st).
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Lemma observe e : cert e -> source_std st (packet_id e) = send st e.
Proof.
  intros (P & K & M & A & S & C & N & V & D).
  pose proof (Stq.neg _ _ H (Pin 53168 288 67) _ _ (proj2 (proj2 (proj2 checked)))
    (LoadLogic.tap_bit _ _ H _ _ _ (proj1 flush_rows))) as X.
  pose proof (conjunction _ _ H _ _ _ _ _ C (StqWrite.flagbit _ _ H _ P) X) as Y.
  pose proof (Stq.neg _ _ H _ _ _ N (StqWrite.flagbit _ _ H _ K)) as Z.
  pose proof (conjunction _ _ H _ _ _ _ _ V Y Z) as F.
  pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ D ltac:(lia)
    (StqWrite.flagbit _ _ H _ M) (full _ _ H _ 32 ltac:(lia) A) (full _ _ H _ 32 ltac:(lia) S)) as W.
  change (good d st 32 (ref (operand_id (packet_id e))) (operand st e)) in W.
  assert (T : flag_of st (valid_id (packet_id e)) = valid st e).
  { change (rd d st (id (valid_id (packet_id e))) = value 1 (Z.b2z (valid st e))) in F.
    unfold flag_of,LoadLogic.flag. rewrite (result _ _ H _ _ _ _ V F). destruct (valid st e);reflexivity. }
  unfold source_std,send,source_word. rewrite T,(result _ _ H _ _ _ _ D (proj2 W)),(Z.mod_small _ _ (proj1 W)).
  reflexivity.
Qed.
Theorem from_execute q : 0 <= q < 64 -> data_in st (port_at q) = effect st q.
Proof.
  intro Q. rewrite (write_eq _ _ H _ Q).
  destruct checked as [X [Y [Z _]]].
  assert (P : ports st = issued st).
  { exact (f_equal2 (@cons HumaStore.std) (observe _ X)
      (f_equal2 (@cons HumaStore.std) (observe _ Y)
        (f_equal2 (@cons HumaStore.std) (observe _ Z) eq_refl))). }
  unfold write,effect. now rewrite P.
Qed.
End Run.
End StqDataSource.
