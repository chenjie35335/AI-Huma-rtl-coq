From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaNative HumaDutBus HumaDutPack HumaDutLdOwnerPins HumaDutExLoadAgPins
 HumaDutExLoadArray.
Import ReadZero Bus Pack LdOwnerPins ExLoadAgPins.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.
From Huma Require Import HumaDutNpcDeepLdWires HumaDutNpcDeepLdEval HumaDutNpcBankCheck.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutExLoadBank HumaDutReadBank HumaDutNpcDeepLdIqLsuResult.

From Huma Require Import HumaDutNpcDeepLdIqLsuDataPins HumaDutNpcDeepLdIqLsuDataGate HumaDutExLoadMux.
Module NpcDeepLdIqLsuBank.
Import ReadZero NpcBankCheck NpcDeepLdEval NpcDeepLdWires NpcDeepLdIqLsuDataPins
 NpcDeepLdIqLsuDataGate.
Definition bank b:=let a:=ReadBank.q0 b in let x:=ReadBank.q1 b in
 ((a++x)++(ReadBank.q2 b++ReadBank.q3 b))%list.
Definition slots:=(bank ExLoadBank.group0++bank ExLoadBank.group1)%list.
Definition locate n :=let p:=nth n slots (Tap 0 0 None 0 0) in
 match Bus.offset p with Some _=>false|None=>Bus.key p=?id (port (Z.of_nat n) 0%nat) end.
Lemma aligned:forallb locate (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque port wires.
Lemma aligned_slot st q:0<=q<64 -> ExLoadBank.read st q=word st (id (port q 0%nat)).
Proof.
 intro Q. pose proof (proj1 (forallb_forall _ _) aligned (Z.to_nat q) ltac:(apply in_seq;lia)) as X.
 unfold locate in X. rewrite Z2Nat.id in X by lia. cbv zeta in X.
 assert (W:ExLoadBank.contents st=map (pick st 32) slots).
 { unfold ExLoadBank.contents,ReadBank.words,ReadBank.val,slots,bank. rewrite !map_app. reflexivity. }
 unfold ExLoadBank.read. rewrite W.
 rewrite (nth_indep _ _ (pick st 32 (Tap 0 0 None 0 0))) by (rewrite length_map; change (Z.to_nat q<64)%nat;lia).
 rewrite map_nth. unfold pick. destruct (Bus.offset _) eqn:B;[discriminate|].
 rewrite (proj1 (Z.eqb_eq _ _) X). reflexivity.
Qed.
Definition val st q i :=word st (id (port q i)).
Lemma mux32 d st o x y z:observed d st -> drives o 32 (VExprCond x (op y) (op z)) ->
 off d st x -> atwidth y 32 -> atwidth z 32 -> word st (id o)=word st (id z).
Proof.
 intros H D A B C.
 destruct (PhysicalPc.get _ _ H _ _ _ _ B) as [_ Y]. destruct (PhysicalPc.get _ _ H _ _ _ _ C) as [Z E].
 apply (ExLoadMux.write _ _ H o _ _ (width_of _ _ _ D)).
 apply (compute _ _ H _ _ _ _ _ _ D). apply resize_same;[lia|exact Z|].
 unfold off,ev,rd in *. cbn [evalExpr]. unfold op,node in *. cbn [evalExpr] in *. rewrite A,Y,E. reflexivity.
Qed.
Lemma outputs d st q: observed d st -> routed d st -> 0<=q<64 -> valid st q ->
 (ordinary st q -> ExLoadBank.read st q=NpcDeepLdIqLsuResult.value st q) /\
 val st q 11%nat=ExLoadBank.read st q.
Proof.
 intros H R Q B.
 destruct (control _ _ _ H R Q B) as [X [Y Z]].
 pose proof (NpcDeepLdIqLsuDataPins.correct q Q) as C.
 unfold data in C. rewrite Z2Nat.id in C by lia. cbv zeta in C.
 rewrite !andb_true_iff in C.
 destruct C as [[[[[[[[A0 A1] A2] A3] A4] [[[A5 A6] A7] A8]] [[[A9 A10] A11] A12]] _] _].
 rewrite (aligned_slot st q Q).
 pose proof (andl _ _ H _ _ _ _ A4 A6 Y) as U.
 pose proof (andl _ _ H _ _ _ _ A1 A5 U) as V.
 pose proof (andl _ _ H _ _ _ _ A9 A10 Z) as W.
 split.
 - intro I. rewrite (mux32 _ _ _ _ _ _ H (drive_ok _ _ _ _ A0) V (width_ok _ _ _ A2) (width_of _ _ _ (drive_ok _ _ _ _ A3))).
   exact (mux32 _ _ _ _ _ _ H (drive_ok _ _ _ _ A3) (X I) (width_ok _ _ _ A7) (width_ok _ _ _ A8)).
 - exact (mux32 _ _ _ _ _ _ H (drive_ok _ _ _ _ A12) W (width_ok _ _ _ A11) (width_of _ _ _ (drive_ok _ _ _ _ A0))).
Qed.
End NpcDeepLdIqLsuBank.
