From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.

From Huma Require Import HumaDutLoadCore.

Import LoadLogic.

From Huma Require Import HumaDutNpcDeepProtect.

From Huma Require Import HumaDutWbRobEdge.

From Huma Require Import HumaDutNpcNextDispatch HumaDutNpcNextExpect.
From Huma Require Import HumaDutStqFastTypeQRWindow HumaDutStqFastTypeQRing HumaDutStqFastTypeQAck HumaDutStqFastTypeQFall HumaDutNpcNextCarry HumaDutNpcNextGates HumaDutNpcNextLowTable HumaDutStqFastTypeQIdentity.
Module NpcDeepJointSilent.
Import NpcNextDispatch NpcNextExpect.
Definition branch st n:=ty st n=1 \/ ty st n=2 \/ ty st n=4.
Lemma exact_type st n : control (ty st n)=true -> branch st n.
Proof.
 unfold control,branch. rewrite !orb_true_iff,!Z.eqb_eq. tauto.
Qed.
Lemma no_memory init env s j n :
 DutTrace.legal init env s j -> (0<j)%nat -> (n<128)%nat ->
 StqFastTypeQRWindow.window (fst(s j)) ->
 branch (fst(s j)) n ->
 StqFastTypeQFall.memory (fst(s j)) n=false.
Proof.
 intros L J N W B. destruct (StqFastTypeQFall.memory (fst(s j)) n) eqn:M;[exfalso|reflexivity].
 destruct (StqFastTypeQAck.actual _ _ _ _ _ L J N M) as (p & [P [T _]] & E).
 destruct (W p P E) as (x & X & A & D & _).
 change (StqFastTypeQIdentity.stored (fst(s j)) p=Z.of_nat n) in T.
 unfold StqFastTypeQRing.store, StqFastTypeQRing.row, StqFastTypeQRing.idx in A.
 rewrite <- D,T,Nat2Z.id in A. destruct B as [B| [B|B]];rewrite B in A;discriminate.
Qed.
Lemma silent init env s j n :
 DutTrace.legal init env s j -> (0<j)%nat -> (n<128)%nat ->
 StqFastTypeQRWindow.window (fst(s j)) ->
 branch (fst(s j)) n ->
 NpcDeepProtect.store_silent (fst(s j)) n.
Proof.
 intros L J N W B.
 pose proof (no_memory _ _ _ _ _ L J N W B) as X.
 destruct (NpcNextLowTable.lookup _ N) as [p [D _]].
 unfold NpcDeepProtect.store_silent. rewrite D.
 assert (Q:nth_error WbRobEdge.tails n = Some (WbRobEdge.entry n)).
 { exact (nth_error_nth' WbRobEdge.tails WbRobEdge.dummy N). }
 rewrite <- (NpcNextGates.entry _ _ _ _ _ _ _ _ _ _ (proj1 NpcNextGates.tables) Q D).
 unfold NpcNextCarry.silent. apply Forall_forall. intros x I. destruct (flag (fst(s j)) x) eqn:F;[|reflexivity].
 assert (A:StqFastTypeQFall.memory (fst(s j)) n=true) by (apply existsb_exists;exists x;auto).
 congruence.
Qed.
End NpcDeepJointSilent.
