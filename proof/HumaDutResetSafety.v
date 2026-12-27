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
From Huma Require Import HumaDutResetEmpty.
Module ResetSafety.
Import Bus Frame NativeStore LoadLogic.
Definition empty := ResetEmpty.empty.
Lemma no_slot st i : word st 58583=0 -> EdgeRetire.rob_valid st i<>1.
Proof.
 intro E. unfold EdgeRetire.rob_valid. rewrite E.
 unfold coqutil.Z.BitOps.bitSlice. rewrite Z.shiftr_0_l,Z.land_0_l. discriminate.
Qed.
Lemma no_gate start env snapshots k : DutTrace.legal start env snapshots k ->
 DutTrace.signal (env k) reset_n_id 1 0 ->
 ~PhysicalGuard.active (fst (snapshots k)).
Proof.
 intros L R A. destruct (proj1 (Retire.enable_iff _ _ _ _ L) A) as [Y _].
 discriminate (Retire.unique _ _ _ _ _ R Y).
Qed.
Lemma after start env snapshots j : DutTrace.legal start env snapshots (S j) ->
 DutTrace.signal (env j) reset_n_id 1 0 ->
 ~PhysicalGuard.active (fst (snapshots (S j))).
Proof.
 intros L R A. destruct (proj1 (EdgeRetire.active_iff _ _ _ _ L) A) as [_ [Y _]].
 discriminate (Retire.unique _ _ _ _ _ R Y).
Qed.
Definition cold env k :=
 DutTrace.signal (env k) reset_n_id 1 0 \/
 exists j,S j=k /\ DutTrace.signal (env j) reset_n_id 1 0.
Lemma disabled start env snapshots k :
 DutTrace.legal start env snapshots k -> cold env k ->
 ~PhysicalGuard.active (fst (snapshots k)).
Proof.
 intros L [R|(j & <- & R)].
 - exact (no_gate _ _ _ _ L R).
 - exact (after _ _ _ _ L R).
Qed.
Lemma residual start env snapshots k :
 DutTrace.legal start env snapshots k -> cold env k ->
 Refinement.residual env snapshots k.
Proof.
 intros L C. set (st:=fst (snapshots k)).
 destruct (ContGate.context _ _ _ _ L) as (d & H & _ & R). fold st in H,R.
 assert (Reset:ContGate.rst st=true -> DutTrace.signal (env k) reset_n_id 1 1).
 { intro E. now rewrite E in R. }
 assert (W:DutTrace.signal (env k) reset_n_id 1 1 ->
   Done.count st=0 /\ word st 58583=0 /\ flag st 89879=false).
 { intros Y. destruct C as [X|(j & <- & X)].
   - discriminate (Retire.unique _ _ _ _ _ X Y).
   - assert (E:Done.count st=0) by exact (RobOccupancy.on_trace _ _ _ _ false L X).
     exact (conj E (empty d st H E)). }
 assert (A:forall i, ContGate.rst st=true -> ContGate.active st i=true -> False).
 { intros i P V. apply Z.eqb_eq in V. exact (no_slot _ i (proj1 (proj2 (W (Reset P)))) V). }
 split.
 - split.
   + intros i I [Y V]. exfalso. exact (no_slot _ i (proj1 (proj2 (W Y))) V).
   + intros i I P V. destruct (V O ltac:(lia)) as (_ & _ & _ & B & _).
     pose proof (proj1 (W (Reset P))) as Z. change (0<Done.count st) in B. lia.
 - split.
   + intros P V. contradiction (A _ P V).
   + split.
     * intros i I P V. contradiction (A _ P V).
     * split.
       -- intros Y t T X. destruct C as [N|(j & <- & N)].
          ++ discriminate (Retire.unique _ _ _ _ _ N Y).
          ++ injection T as Et. rewrite Et in X. discriminate (Retire.unique _ _ _ _ _ N X).
       -- intros Y. unfold TrapNextReplay.failure,TrapNext.xret_fault. fold st.
          rewrite (proj2 (proj2 (W Y))),andb_false_r. reflexivity.
Qed.
Theorem safe start env snapshots k :
 DutTrace.legal start env snapshots k -> cold env k ->
 DutTrace.safe (fst (snapshots k)).
Proof.
 intros L C. apply (proj2 (Safety.split_ports _ _ _ _ L)).
 split.
 - exact (PhysicalGuard.disabled _ _ _ _ L (disabled _ _ _ _ L C)).
 - exact (proj2 (Refinement.diagnostics _ _ _ _ L) (residual _ _ _ _ L C)).
Qed.
Lemma prepared start env snapshots k :
 DutTrace.legal start env snapshots k -> cold env k ->
 Refinement.prepared env snapshots k.
Proof.
 intros L C _ j E old i P. subst k. exfalso.
 exact (disabled _ _ _ _ L C (proj2 (EdgeRetire.active_iff _ _ _ _ L) P)).
Qed.
Lemma beginning start env snapshots k :
 DutTrace.legal start env snapshots k -> (k<=1)%nat -> cold env k.
Proof.
 intros (m & ins & outs & rows & _ & _ & _ & _ & _ & R & _) B.
 assert (k=O \/ k=S O) as [-> | ->] by lia.
 - now left.
 - right. now exists O.
Qed.
Theorem first_two start env snapshots k :
 DutTrace.legal start env snapshots k -> (k<=1)%nat ->
 ~PhysicalGuard.active (fst (snapshots k)) /\
 Refinement.prepared env snapshots k /\ DutTrace.safe (fst (snapshots k)).
Proof.
 intros L B. pose proof (beginning _ _ _ _ L B) as C.
 exact (conj (disabled _ _ _ _ L C) (conj (prepared _ _ _ _ L C) (safe _ _ _ _ L C))).
Qed.
End ResetSafety.
