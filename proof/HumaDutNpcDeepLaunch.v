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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPacket HumaDutRobDoneIssue
 HumaDutNpcNextHistory HumaDutNpcNextOrigin HumaDutNpcNextPort HumaDutNpcNextLife
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract.
Module NpcDeepLaunch.
Import RobExecute RobIssueData.
(* Completion does not require a misprediction. Both correctly predicted
   and redirected executions are sampled one edge after acceptance. *)
Lemma available d st l : observed d st ->
  NpcNextPacket.issued st l = true -> flag st (slot l) = true.
Proof.
  intro H.
  destruct l.
  - pose proof (CsrIrq.land d st H 53163 295 58 236673 53168 _ _ ltac:(vm_compute;reflexivity)
      (tap_bit d st H 236673 849 701 ltac:(vm_compute;auto))
      (tap_bit d st H 53168 288 67 ltac:(vm_compute;auto))) as A.
    pose proof (CsrIrq.land d st H 53166 296 114 53163 53165 _ _ ltac:(vm_compute;reflexivity)
      A (tap_bit d st H 53165 110 396 ltac:(vm_compute;auto))) as C.

    change (flag st 53166=true -> flag st 236673=true).
    rewrite (ReadRoute.bit_value _ _ _ _ C),!andb_true_iff. tauto.
  - pose proof (CsrIrq.land d st H 53141 295 57 236644 53168 _ _ ltac:(vm_compute;reflexivity)
      (tap_bit d st H 236644 849 672 ltac:(vm_compute;auto))
      (tap_bit d st H 53168 288 67 ltac:(vm_compute;auto))) as A.
    pose proof (CsrIrq.land d st H 53144 296 113 53141 53143 _ _ ltac:(vm_compute;reflexivity)
      A (tap_bit d st H 53143 110 395 ltac:(vm_compute;auto))) as C.

    change (flag st 53144=true -> flag st 236644=true).
    rewrite (ReadRoute.bit_value _ _ _ _ C),!andb_true_iff. tauto.
Qed.
Theorem recent start env snapshots j l :
  DutTrace.legal start env snapshots (S j) ->
  NpcNextPacket.issued (fst (snapshots (S j))) l=true ->
  DutTrace.signal (env j) reset_n_id 1 1 /\ flag (fst (snapshots j)) (issued l)=true.
Proof.
  intros L C.
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (available _ _ l H C) as T.
  destruct (DutEdge.at_edge _ _ _ _ L) as [f [F U]].
  pose proof (DutEdge.previous _ _ _ _ L) as K.
  destruct (DutInput.at_edge _ _ _ _ K) as [g [G [A D]]].
  destruct (RobCapacity.reset_value _ _ _ _ K) as [b R].
  assert (X:PhysicalGuard.read g (fst (snapshots j)) 2 b)
    by exact (eq_trans (A _ _ _ Retire.reset_row) (proj2 R)).
  assert (V:word (fst (snapshots (S j))) (slot l) =
      if b then Z.b2z (flag (fst (snapshots j)) (issued l)) else 0).
  { destruct l.
    - unfold slot,issued. rewrite (RobCursor.capture _ _ _ 236673 1 329032 849 701 514 201 F U
        ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)).
      pose proof (RobHead.g _ _ G 329032 514 201 1 (node 53179) 0 b (Z.b2z (flag (fst (snapshots j)) 53176))
        ltac:(vm_compute;reflexivity) ltac:(lia) X ltac:(lia) ltac:(destruct (flag (fst (snapshots j)) 53176);cbn;lia)
        (valid1 _ _ G)) as W.
      unfold word at 1. rewrite (WbBase.observed_pin _ _ _ _ _ W). reflexivity.
    - unfold slot,issued. rewrite (RobCursor.capture _ _ _ 236644 1 329236 849 672 514 167 F U
        ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)).
      pose proof (RobHead.g _ _ G 329236 514 167 1 (node 53157) 0 b (Z.b2z (flag (fst (snapshots j)) 53154))
        ltac:(vm_compute;reflexivity) ltac:(lia) X ltac:(lia) ltac:(destruct (flag (fst (snapshots j)) 53154);cbn;lia)
        (valid0 _ _ G)) as W.
      unfold word at 1. rewrite (WbBase.observed_pin _ _ _ _ _ W). reflexivity. }
  unfold flag in T. rewrite V in T. destruct b;[|discriminate]. split; [exact R|].
  destruct (flag (fst (snapshots j)) (issued l));[reflexivity|discriminate].
Qed.

Definition field st l i w := StqWrite.cut (word st (channel l)) i w.
Definition opcode st l := field st l 0 5.
Definition mask (l:bool) := if l then 53175 else 53153.
Lemma admitted d st l : observed d st -> flag st (issued l) = true ->
  opcode st l = 0 \/ opcode st l = 2.
Proof.
  intros H I.
  assert (A:PhysicalGuard.read d st (mask l) ((opcode st l =? 0) || (opcode st l =? 2))).
  { destruct (good_tap d st H 5 (base l) ltac:(lia)
      ltac:(destruct l;vm_compute;repeat constructor;discriminate)) as [B V].
    assert (J:pick st 5 (base l) = opcode st l) by (destruct l;reflexivity).
    rewrite J in B,V.
    apply (compute _ _ H (mask l) 1 (if l then 324%nat else 296%nat) (if l then 38%nat else 903%nat)
      (VExprBinOp VBinShr (RV.lit 32 5) (VExprBinOp VBinMul (tap_expr 5 (base l)) (RV.lit 32 1))) _
      ltac:(destruct l;vm_compute;reflexivity)).
    unfold ev,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st). rewrite V.
    set (n:=Z.to_nat (opcode st l)). assert (X:opcode st l=Z.of_nat n) by (unfold n;lia).
    assert (N:(n<32)%nat) by lia. rewrite X. clear X. unfold n in N. fold n in N.
    do 32 (destruct n;[reflexivity|]). lia. }
  assert (Y:flag st (mask l)=true).
  { destruct l.
    - pose proof (CsrIrq.land _ _ H 53176 510 1137 53174 53175 _ _ ltac:(vm_compute;reflexivity)
        (tap_bit _ _ H 53174 508 450 ltac:(vm_compute;auto))
        (tap_bit _ _ H 53175 324 38 ltac:(vm_compute;auto))) as Q.
      change (flag st 53176=true) in I. rewrite (ReadRoute.bit_value _ _ _ _ Q) in I.
      exact (proj2 (proj1 (andb_true_iff _ _) I)).
    - pose proof (CsrIrq.land _ _ H 53154 510 1071 53152 53153 _ _ ltac:(vm_compute;reflexivity)
        (tap_bit _ _ H 53152 508 416 ltac:(vm_compute;auto))
        (tap_bit _ _ H 53153 296 903 ltac:(vm_compute;auto))) as Q.
      change (flag st 53154=true) in I. rewrite (ReadRoute.bit_value _ _ _ _ Q) in I.
      exact (proj2 (proj1 (andb_true_iff _ _) I)). }
  rewrite (ReadRoute.bit_value _ _ _ _ A),orb_true_iff,!Z.eqb_eq in Y. exact Y.
Qed.
End NpcDeepLaunch.
