From Coq Require Import List ZArith Bool Lia PrimString Permutation.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs declsVModuleDecl.

From Huma Require Import HumaDutEnvironment HumaDutRefinement HumaDutResetSafety HumaDutEdge
 HumaDutSafety HumaDutRobDoneCapacity HumaDutResetWindow HumaDutResetReplies HumaDutResetFifthSafe HumaDutFrame HumaDutEdgeRetire HumaDutResetOffers HumaDutRetire.
Module Validation.
Import Refinement.
Definition warm env k (span:nat) :=
 (span<k)%nat /\ forall j,(j<=k<=j+span)%nat -> DutTrace.signal (env j) reset_n_id 1 1.
Lemma window start env snapshots k span : DutTrace.legal start env snapshots k ->
 warm env k span \/ exists j,(j<=k<=j+span)%nat /\ DutTrace.signal (env j) reset_n_id 1 0.
Proof.
 intro L.
 assert (P:forall j,(j<=k)%nat -> DutTrace.legal start env snapshots j).
 { destruct L as (m & ins & outs & rows & M & I & O & X & F & S & T).
   intros j J. exists m,ins,outs,rows.
   refine (conj M (conj I (conj O (conj X (conj F (conj S _)))))).
   intros n N. apply T;lia. }
 destruct (le_dec k span) as [N|N].
 - right. exists O. split;[lia|].
   destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & R & _). exact R.
 - assert (Q:forall n,(n<=k)%nat ->
     (forall j,(j<=n)%nat -> (j<=k<=j+span)%nat -> DutTrace.signal (env j) reset_n_id 1 1) \/
     exists j,(j<=k<=j+span)%nat /\ DutTrace.signal (env j) reset_n_id 1 0).
   { induction n as [|n IH];intro B.
     - left. intros;exfalso;lia.
     - destruct IH as [T|E];[lia| |right;exact E].
       destruct (RobCapacity.reset_value _ _ _ _ (P _ B)) as [[|] R].
       + left. intros j J K. destruct (Nat.eq_dec j (S n)) as [->|D];[exact R|apply T;lia].
       + destruct (le_dec k (S n+span)) as [W|W].
         * right. exists (S n). split;[lia|exact R].
         * left. intros;exfalso;lia. }
   destruct (Q k ltac:(lia)) as [T|E];[left|right;exact E].
   split;[lia|intros;apply T;lia].
Qed.
Lemma age4 start env s k :
 DutTrace.legal start env s k -> PhysicalGuard.active (fst (s k)) ->
 warm env k 4.
Proof.
 intros L A. destruct (ResetWindow.active_age _ _ _ _ L A) as [K R].
 assert (No:forall t,k=S (S (S (S t))) -> ~DutTrace.signal (env t) reset_n_id 1 0).
 { intros t E Z. subst k.
   pose proof (DutEdge.previous _ _ _ _ L) as P.
   destruct (Frame.at_edge _ _ _ _ P) as [d H].
   destruct (proj1 (EdgeRetire.active_iff _ _ _ _ L) A) as (_ & _ & V).
   exact (ResetSafety.no_slot _ _ (proj1 (ResetSafety.empty _ _ H
      (ResetOffers.empty_third _ _ _ _ P Z))) V). }
 split.
 - destruct (Nat.eq_dec k 4) as [E|D];[|lia].
   destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & Z & _).
   exfalso. exact (No O E Z).
 - intros t T. destruct (le_dec k (t+3)) as [B|B];[apply R;lia|].
   assert (P:DutTrace.legal start env s t).
   { destruct L as (m & ins & outs & rows & M & I & O & X & F & S & U).
     exists m,ins,outs,rows. refine (conj M (conj I (conj O (conj X (conj F (conj S _)))))).
     intros j J. apply U;lia. }
   destruct (DutEnvironment.sync _ _ _ _ P) as [[|] [Z _]];[exact Z|].
   exfalso. exact (No t ltac:(lia) Z).
Qed.
Theorem execution start env : exists snapshots, forall k,
 (DutEnvironment.admissible start env k <-> DutTrace.legal start env snapshots k) /\
 (forall other, DutTrace.legal start env other k ->
   forall j, (j<=k)%nat -> other j=snapshots j) /\
 (DutEnvironment.admissible start env k ->
  (forall j, (j<=k)%nat -> warm env j 4 -> prepared env snapshots j) ->
  ((forall j, (j<=k)%nat -> DutTrace.safe (fst (snapshots j))) <->
   (forall j, (j<=k)%nat -> warm env j 4 -> residual env snapshots j))).
Proof.
 destruct (Refinement.execution start env) as [snapshots H].
 exists snapshots. intro k. destruct (H k) as [E [U R]].
 split; [exact E|]. split; [exact U|]. intros A Q.
 assert (P:forall j,(j<=k)%nat -> DutTrace.legal start env snapshots j).
 { destruct (proj1 E A) as (m & ins & outs & rows & M & I & O & X & F & S & T).
   intros j J. exists m,ins,outs,rows.
   refine (conj M (conj I (conj O (conj X (conj F (conj S _)))))).
   intros n N. apply T;lia. }
 assert (B:forall j,(j<=k)%nat -> prepared env snapshots j).
 { intros j J. destruct (window _ _ _ _ 4 (P j J)) as [W|[n [B0 C]]].
   - exact (Q j J W).
   - intros _ r Eq old i Event. subst j. exfalso.
     destruct (age4 _ _ _ _ (P _ J) (proj2 (EdgeRetire.active_iff _ _ _ _ (P _ J)) Event)) as [_ Warm].
     discriminate (Retire.unique _ _ _ _ _ (Warm n B0) C). }
 rewrite (R A B). split;[intros T j J _;exact (T j J)|].
 intros T j J. destruct (window _ _ _ _ 4 (P j J)) as [W|[n [B0 C]]].
 - exact (T j J W).
 - assert (S:DutTrace.safe (fst (snapshots j))).
   { exact (ResetFifthSafe.window _ _ _ n _ (P j J) C B0). }
   exact (proj1 (Refinement.diagnostics _ _ _ _ (P j J))
     (proj2 (proj1 (Safety.split_ports _ _ _ _ (P j J)) S))).
Qed.
End Validation.
