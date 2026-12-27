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
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutInitial HumaDutInitialSweep HumaDutInitialBoot HumaDutInitialOrder
 HumaDutDivChecks HumaDutDivTotal HumaDutInputState HumaDutEdge HumaDutFrame.
From Huma Require Import HumaDutInitialPass HumaDutEdgeState.
From Huma Require Import HumaDutRun HumaDutEnvironment HumaDutDeterministic.
Module DutContinuation.
(* Changes after the observed prefix cannot affect any previously
   computed state, including the pending FF update map. *)
Lemma change_future start env env' trace k :
 DutTrace.legal start env trace k ->
 (forall j,(j<=k)%nat -> env' j=env j) ->
 DutTrace.legal start env' trace k.
Proof.
 intros (m & ins & outs & rows & M & I & O1 & R & A & B & S) E.
 exists m,ins,outs,rows. refine (conj M (conj I (conj O1 (conj R (conj A _))))).
 split;[now rewrite E by lia|].
 intros j J. unfold DutTrace.sample. rewrite E by exact J. exact (S _ J).
Qed.
Definition typed_after env k := forall ins,unpack_pages inputs=Some ins ->
 forall j,(k<j)%nat -> Forall (DutTrace.defined (env j)) ins.
Theorem extend : DutRun.advances ->
 forall start env trace k env',
 DutTrace.legal start env trace k ->
 (forall j,(j<=k)%nat -> env' j=env j) -> typed_after env' k ->
 exists trace', (forall j,(j<=k)%nat -> trace' j=trace j) /\
 forall n,DutTrace.legal start env' trace' n.
Proof.
 intros A start env trace k env' L Same Later.
 pose proof (change_future _ _ _ _ _ L Same) as K.
 destruct (DutEnvironment.necessary _ _ _ _ K) as (ins & rows & I & R & Init & Reset & Earlier).
 destruct (DutEnvironment.exact_inputs A start env') as [trace' H].
 exists trace'. assert (V:forall n,DutTrace.legal start env' trace' n).
 { intro n. apply H. exists ins,rows. refine (conj I (conj R (conj Init (conj Reset _)))).
   intros j J. destruct (le_dec j k) as [B|B];[apply Earlier;exact B|apply (Later _ I);lia]. }
 exact (conj (DutDeterministic.same _ _ _ _ _ (V k) K) V).
Qed.
(* Stronger than existence of a reset sample: every legal history can
   continue for an unbounded number of additional steps. *)
Theorem unbounded : DutRun.advances ->
 forall start env trace k,DutTrace.legal start env trace k ->
 exists env' trace', (forall j,(j<=k)%nat -> env' j=env j /\ trace' j=trace j) /\
 forall n,DutTrace.legal start env' trace' n.
Proof.
 intros A start env trace k L.
 pose (next:=fun j=>if Nat.leb j k then env j else env k).
 assert (E:forall j,(j<=k)%nat -> next j=env j).
 { intros j J. unfold next. now rewrite (proj2 (Nat.leb_le _ _) J). }
 assert (V:typed_after next k).
 { intros ins I j J. unfold next. rewrite (proj2 (Nat.leb_gt _ _) J).
   destruct (DutEnvironment.necessary _ _ _ _ L) as (xs & rows & X & _ & _ & _ & Y).
   rewrite I in X. injection X as <-. apply Y;lia. }
 destruct (extend A _ _ _ _ _ L E V) as (trace' & Agree & K).
 exists next,trace'. split;[intros j J;exact (conj (E j J) (Agree j J))|exact K].
Qed.
End DutContinuation.
