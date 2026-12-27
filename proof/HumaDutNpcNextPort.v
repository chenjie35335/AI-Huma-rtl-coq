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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutSeqFetch HumaDutFetchLine.
From Huma Require Import HumaDutSeqCompare.
From Huma Require Import HumaDutSeqBranches HumaDutSeqFault HumaDutReadTree.
From Huma Require Import HumaDutSeqTotal HumaDutUValue.
Import SeqCompare.
From Huma Require Import HumaDutStq HumaDutCsrIrq.
From Huma Require Import HumaDutNpcNextCond HumaDutNpcNextMux.
From Huma Require Import HumaDutArbBus HumaDutExMulMask HumaDutStqWrite HumaDutNpcNextBru.
From Huma Require Import HumaDutNpcNextPacket HumaDutReadZero HumaDutWbRob HumaDutWbRobLine HumaDutWbRobDecode.
Module NpcNextPort.
Import NpcNextPacket ReadZero.
Definition port (l:bool) := WbRob.Winner
  (if l then (L 53287 309 3) else (L 53283 309 0)) (if l then (L 53166 296 114) else (L 53144 296 113)) (if l then (L 57657 0 328) else (L 57645 0 326)) (if l then (L 57658 297 819) else (L 57646 297 813)).
Definition branch (l:bool) := if l then (L 57655 322 561) else (L 57644 322 430).
Definition data (l:bool) := if l then (L 57661 329 378) else (L 57649 329 376).
Definition control st l := NpcNextBru.op st l = 0 \/ NpcNextBru.op st l = 2.
Definition hit st l n := issued st l && (tag st l =? n).
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma completion l : B (id (WbRob.completion (port l))) (issued st l).
Proof.
  destruct l.
  - assert (T:B 57657 true).
    { apply (Frame.compute _ _ H 57657 1 0 328 (VExprUniOp VUniNeg (RV.resize 1 (RV.lit 1 0))) 1
        ltac:(vm_compute;reflexivity)). reflexivity. }
    pose proof (gate_and _ _ H 57658 297 819 53166 57657 _ _ ltac:(vm_compute;reflexivity)
      (tap_bit _ _ H 53166 296 114 ltac:(vm_compute;auto)) T) as X. rewrite andb_true_r in X. exact X.
  - assert (T:B 57645 true).
    { apply (Frame.compute _ _ H 57645 1 0 326 (VExprUniOp VUniNeg (RV.resize 1 (RV.lit 1 0))) 1
        ltac:(vm_compute;reflexivity)). reflexivity. }
    pose proof (gate_and _ _ H 57646 297 813 53144 57645 _ _ ltac:(vm_compute;reflexivity)
      (tap_bit _ _ H 53144 296 113 ltac:(vm_compute;auto)) T) as X. rewrite andb_true_r in X. exact X.
Qed.
Lemma select l n p :
  WbRobLine.wired_line (port l) n p -> 0<=n<128 ->
  B (id (WbRobLine.pulse p)) (hit st l n).
Proof.
  intros [C G] N.
  assert (T:proper 7 (WbRob.slot (port l) 101)) by
    (destruct l;vm_compute;repeat constructor;discriminate).
  pose proof (WbRobDecode.compare _ _ H _ _ _ C T N) as V.
  pose proof (ReadZero.logical _ _ H _ _ _ _ _ G (completion l) V) as E.
  unfold hit. destruct (issued st l) eqn:I;[|exact E].
  pose proof (proj1 (proj2 (extract d st H l I))) as K.
  rewrite <- K. destruct l;exact E.
Qed.
Lemma classified k p n g r m t b q a w :
  row_at cells p n = Some (eqn k (VExprUniOp VUniNot (tap_expr 5 t))) ->
  row_at cells r m = Some (eqn g (VExprBinOp VBinEq (tap_expr 5 t) (RV.lit 5 2))) ->
  row_at cells q a = Some (eqn b (VExprBinOp VBinBOr (node k) (node g))) ->
  proper 5 t -> pick st 5 t = w -> w=0 \/ w=2 -> B b true.
Proof.
  intros K G P T R C.
  destruct (good_tap d st H 5 _ ltac:(lia) T) as [X Y]. rewrite R in Y.
  assert (A:B k (w =? 0)).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ K).
    unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in Y. rewrite Y.
    destruct C as [->| ->];reflexivity. }
  assert (D:B g (w =? 2)).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ G).
    unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in Y. rewrite Y.
    destruct C as [->| ->];reflexivity. }
  pose proof (gate_or _ _ H _ _ _ _ _ _ _ P A D) as F. destruct C as [->| ->];exact F.
Qed.
Lemma payload l : issued st l = true -> control st l ->
  B (id (branch l)) true /\
  Select.good d st 32 (op (data l)) (NpcNextBru.diag st l).
Proof.
  intros I C. destruct (extract d st H l I) as [D [_ A]]. destruct l.
  - pose proof (classified 57653 315 161 57654 315 162 (WbRob.slot (port true) 108)
      57655 322 561 (NpcNextBru.op st true) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;repeat constructor;discriminate) A C) as T.
    split;[exact T|].
    pose proof (gate_or _ _ H 57660 325 104 57655 57659 _ _ ltac:(vm_compute;reflexivity) T
      (tap_bit _ _ H 57659 32 476 ltac:(vm_compute;auto))) as G.
    rewrite <- D. exact (LoadLogic.mux _ _ H 57661 329 378 32 57660
      (tap_expr 32 (WbRob.slot (port true) 68)) (RV.lit 32 0) true _ 0
      ltac:(vm_compute;reflexivity) ltac:(lia) G
      (good_tap d st H 32 (WbRob.slot (port true) 68) ltac:(lia)
        ltac:(vm_compute;repeat constructor;discriminate)) ltac:(split;[lia|reflexivity])).
  - pose proof (classified 57642 315 28 57643 315 29 (WbRob.slot (port false) 108)
      57644 322 430 (NpcNextBru.op st false) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;repeat constructor;discriminate) A C) as T.
    split;[exact T|].
    pose proof (gate_or _ _ H 57648 325 102 57644 57647 _ _ ltac:(vm_compute;reflexivity) T
      (tap_bit _ _ H 57647 32 475 ltac:(vm_compute;auto))) as G.
    rewrite <- D. exact (LoadLogic.mux _ _ H 57649 329 376 32 57648
      (tap_expr 32 (WbRob.slot (port false) 68)) (RV.lit 32 0) true _ 0
      ltac:(vm_compute;reflexivity) ltac:(lia) G
      (good_tap d st H 32 (WbRob.slot (port false) 68) ltac:(lia)
        ltac:(vm_compute;repeat constructor;discriminate)) ltac:(split;[lia|reflexivity])).
Qed.
End Run.
End NpcNextPort.
