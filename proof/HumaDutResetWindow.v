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
From Huma Require Import HumaDutBus HumaDutFrame HumaDutStore HumaDutLoadCore HumaDutCsrIrq
 HumaDutReadRoute HumaDutRetire HumaDutEdge HumaDutEdgeRetire HumaDutPriority
 HumaDutIrqWindow HumaDutRobDoneBase HumaDutRobDoneGrant HumaDutRobDoneOccupancy
 HumaDutRefinement HumaDutSafety HumaDutMemReadyDone HumaDutTrapNextReplay
 HumaDutTrapNext HumaDutContNextGate HumaDutMatchDiagJoint.
Local Open Scope Z_scope.
From Huma Require Import HumaDutRobDoneCapacity HumaDutResetSafety HumaDutResetDispatch.
Module ResetWindow.
Import Bus Frame NativeStore LoadLogic ResetSafety.
Definition quiet env snapshots k :=
 ~PhysicalGuard.active (fst (snapshots k)) /\
 Refinement.prepared env snapshots k /\ DutTrace.safe (fst (snapshots k)).
Lemma blocked start env snapshots j :
 DutTrace.legal start env snapshots (S (S j)) ->
 DutTrace.signal (env j) reset_n_id 1 0 ->
 ~PhysicalGuard.active (fst (snapshots (S (S j)))).
Proof.
 intros L R A. destruct (proj1 (EdgeRetire.active_iff _ _ _ _ L) A) as (_ & _ & V).
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 destruct (Frame.at_edge _ _ _ _ K) as [d H].
 exact (no_slot _ _ (proj1 (empty _ _ H (RobOccupancy.on_trace _ _ _ _ false K R))) V).
Qed.
Lemma residual start env snapshots j :
 DutTrace.legal start env snapshots (S (S j)) ->
 DutTrace.signal (env j) reset_n_id 1 0 ->
 Refinement.residual env snapshots (S (S j)).
Proof.
 intros L R. pose (st:=fst (snapshots (S (S j)))).
 destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 pose proof (ResetDispatch.empty_again _ _ _ _ L R) as Count. fold st in Count.
 destruct (empty d st H Count) as [Z F].
 assert (A:forall i, ContGate.active st i=true -> False).
 { intros i V. apply Z.eqb_eq in V. exact (no_slot _ i Z V). }
 split.
 - split.
   + intros i I [_ V]. exfalso. exact (no_slot _ i Z V).
   + intros i I P V. destruct (V O ltac:(lia)) as (_ & _ & _ & B & _).
     change (0<Done.count st) in B. lia.
 - split.
   + intros _ V. contradiction (A _ V).
   + split.
     * intros i I _ V. contradiction (A _ V).
     * split.
       -- intros Y t T X U. injection T as Et. rewrite Et in U.
          discriminate (Retire.unique _ _ _ _ _ R U).
       -- intros Y. unfold TrapNextReplay.failure,TrapNext.xret_fault. fold st.
          rewrite F,andb_false_r. reflexivity.
Qed.
Theorem third start env snapshots j :
 DutTrace.legal start env snapshots (S (S j)) ->
 DutTrace.signal (env j) reset_n_id 1 0 ->
 quiet env snapshots (S (S j)).
Proof.
 intros L R. pose proof (blocked _ _ _ _ L R) as N.
 split;[exact N|]. split.
 - intros _ k E old i P. injection E as ->. exfalso.
   exact (N (proj2 (EdgeRetire.active_iff _ _ _ _ L) P)).
 - apply (proj2 (Safety.split_ports _ _ _ _ L)). split.
   + exact (PhysicalGuard.disabled _ _ _ _ L N).
   + exact (proj2 (Refinement.diagnostics _ _ _ _ L) (residual _ _ _ _ L R)).
Qed.
Theorem window start env snapshots j k :
 DutTrace.legal start env snapshots k -> DutTrace.signal (env j) reset_n_id 1 0 ->
 (j<=k<=j+2)%nat -> quiet env snapshots k.
Proof.
 intros L R B. destruct (Nat.eq_dec k (S (S j))) as [->|N];[exact (third _ _ _ _ L R)|].
 assert (C:cold env k).
 { assert (k=j \/ k=S j) as [-> | ->] by lia;[now left|right;now exists j]. }
 exact (conj (disabled _ _ _ _ L C) (conj (prepared _ _ _ _ L C) (safe _ _ _ _ L C))).
Qed.
Theorem first_three start env snapshots k :
 DutTrace.legal start env snapshots k -> (k<=2)%nat -> quiet env snapshots k.
Proof.
 intros L K. pose proof L as (m & ins & outs & rows & _ & _ & _ & _ & _ & R & _).
 exact (window _ _ _ O _ L R ltac:(lia)).
Qed.
(* The checker consumes the ROB mask one edge later. *)
Theorem checker_window start env snapshots j k :
 DutTrace.legal start env snapshots k -> DutTrace.signal (env j) reset_n_id 1 0 ->
 (j<=k<=j+3)%nat ->
 ~PhysicalGuard.active (fst (snapshots k)) /\ Refinement.prepared env snapshots k /\
 Forall (DutTrace.guarded (fst (snapshots k))) (List.concat checker_ports).
Proof.
 intros L R B.
 assert (N:~PhysicalGuard.active (fst (snapshots k))).
 { destruct (le_dec k (j+2)) as [K|K].
   - exact (proj1 (window _ _ _ _ _ L R ltac:(lia))).
   - assert (k=S (S (S j))) as -> by lia.
     pose proof (DutEdge.previous _ _ _ _ L) as P.
     destruct (Frame.at_edge _ _ _ _ P) as [d H].
     intro A. destruct (proj1 (EdgeRetire.active_iff _ _ _ _ L) A) as (_ & _ & V).
     exact (no_slot _ _ (proj1 (empty _ _ H (ResetDispatch.empty_again _ _ _ _ P R))) V). }
 split;[exact N|]. split;[|exact (PhysicalGuard.disabled _ _ _ _ L N)].
 intros _ p E old i P. subst k. exfalso. exact (N (proj2 (EdgeRetire.active_iff _ _ _ _ L) P)).
Qed.
Theorem active_age start env snapshots k :
 DutTrace.legal start env snapshots k -> PhysicalGuard.active (fst (snapshots k)) ->
 (4<=k)%nat /\ forall j,(j<=k<=j+3)%nat -> DutTrace.signal (env j) reset_n_id 1 1.
Proof.
 intros L A.
 assert (N:forall j,(j<=k<=j+3)%nat -> ~DutTrace.signal (env j) reset_n_id 1 0)
   by (intros j J R;exact (proj1 (checker_window _ _ _ _ _ L R J) A)).
 split.
 - destruct (le_dec 4 k);[assumption|]. exfalso.
   destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & R & _).
   exact (N O ltac:(lia) R).
 - intros j J. assert (K:DutTrace.legal start env snapshots j).
   { destruct L as (m & ins & outs & rows & M & I & O1 & R & D & Z & S).
     exists m,ins,outs,rows. refine (conj M (conj I (conj O1 (conj R (conj D (conj Z _)))))).
     intros n B. apply S. lia. }
   destruct (RobCapacity.reset_value _ _ _ _ K) as [[] V];[exact V|exfalso;exact (N j J V)].
Qed.
End ResetWindow.
