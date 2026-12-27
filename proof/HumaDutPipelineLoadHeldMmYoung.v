From Huma Require Import HumaDutRobDoneHistory.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutEdge.
Import LoadLogic.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutMatchPath.

From Huma Require Import HumaDutStqFastTypeQPlain.

From Huma Require Import HumaDutStqFastTypeQREdge.

From Huma Require Import HumaDutStqFastTypeQBBirth .
From Huma Require Import HumaDutStqFastTypeQBTrace .
From Huma Require Import HumaDutStqFastTypeQBOrder .

From Huma Require Import HumaDutStqFastTypeQBOrigin HumaDutStqFastTypeQBChronology.
From Huma Require Import HumaDutStqFastTypeQBSpan HumaDutStqFastTypeQBSiblings.
From Huma Require Import HumaDutStqFastTypeQBKeep .

From Huma Require Import HumaDutStqFastTypeQBDispatchOrder.
From Huma Require Import HumaDutStqFastTypeQBGrantAt .

From Huma Require Import HumaDutStqFastTypeQBCpOlder.
From Huma Require Import HumaDutStqFastTypeQBCpAge HumaDutNpcDeepTagUnited HumaDutFrontRetired.
Module PipelineLoadHeldMmYoung.
Import StqFastTypeQBTrace StqFastTypeQBBirth StqFastTypeQBOrder StqFastTypeQBOrigin
 StqFastTypeQBChronology StqFastTypeQBCpOlder StqFastTypeQBKeep.
Theorem absent init env s q n u i a b :
 DutTrace.legal init env s (S q) -> StqFastTypeQPlain.no_atomic s (S q) -> 
 (0<u<q)%nat -> branch env s q n u i -> branch env s q (slot (fst(s q))) a b ->
 flag (fst(s q)) 236994=true -> StqFastTypeQBTrace.tagged s q (label (fst(s q))) u i -> younger a b u i.
Proof.
 intros L N U Br G M Mark.
 destruct (Bool.bool_dec ((a <? u)%nat || ((a =? u)%nat && (b <? i)%nat)) true) as [Ord|Ord].
 { unfold younger. now rewrite orb_true_iff,andb_true_iff,Nat.eqb_eq,!Nat.ltb_lt in Ord. }
 exfalso. assert (Y:~younger a b u i) by (unfold younger;now rewrite orb_true_iff,andb_true_iff,Nat.eqb_eq,!Nat.ltb_lt in Ord).
 destruct (NpcDeepTagUnited.maintained _ _ _ _ L N (FrontRetired.pending _ _ _ _ L N)) as [D [_ Grants]].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (proj1 G) as [F [R _]]. pose proof (proj1 (proj2 G)) as W.
 pose proof (proj1 (proj2 Br)) as I.
 pose proof (MatchPath.earlier _ _ _ _ a P ltac:(lia)) as LA.
 pose proof (StqFastTypeQREdge.positive _ _ _ _ LA (proj1 (R a ltac:(lia)))) as A0.
 destruct (dispatch _ _ _ _ _ LA A0 W) as (r&B&E&_&C).
 pose proof (MatchPath.earlier _ _ _ _ u P ltac:(lia)) as LU.
 destruct (dispatch _ _ _ _ _ LU (proj1 U) I) as (t&T&Z&On&O).
 rewrite (StqFastTypeQBDispatchOrder.ordered _ _ _ _ a b u i r t P ltac:(lia) ltac:(lia) W I B T) in Y.
 unfold younger in Y.
 destruct (StqFastTypeQBGrantAt.align _ _ _ _ P (Grants q ltac:(lia)) M a b G r B C) as [[X Eq] _].
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 set (k:=label (fst(s q))) in *.
 assert (K:0<=k<32) by exact (proj1 (PhysicalPc.get d _ H 236989 5 849 1017 ltac:(vm_compute;auto))).
 rewrite (StqFastTypeQBChronology.tagged _ _ _ _ u i _ _ P ltac:(lia) I K T) in Mark.
 destruct Mark as [Born V].
 destruct (Nat.eq_dec t r) as [->|Other].
 - destruct Born as [Z0|[h [J Z0]]];[congruence|].
   pose proof (proj1 (Eq h ltac:(pose proof (proj1 I);lia)) Z0). lia.
 - pose proof (StqFastTypeQBSpan.dispatch_safe _ _ _ _ _ _ LU (proj1 U) I T) as Safe.
   pose proof (StqFastTypeQBSiblings.installed _ _ _ _ _ _ (MatchPath.earlier _ _ _ _ (S t) L ltac:(lia))
     (proj1 I) K On O (V t ltac:(lia)) Born) as Install.
   apply (Bool.diff_true_false). rewrite <-X. symmetry.
   apply (persist _ _ _ r (S t) k (MatchPath.earlier _ _ _ _ r L ltac:(lia)) ltac:(lia) K Install);
     [intros x Z0;apply V;lia|].
   intros x X0 Now. destruct (Nat.lt_ge_cases x u) as [Small|Large].
   + destruct (Safe x ltac:(lia)) as [Pow [Flush Rec]].
     split;[exact Pow|split;[exact Flush|rewrite Rec;discriminate]].
   + split;[exact (proj1 (StqFastTypeQBCpAge.later_branch _ _ _ _ _ _ _ x P ltac:(intros t1 Z1;apply D;lia) Br ltac:(lia)))|].
     refine (older _ _ _ x u i t k (MatchPath.earlier _ _ _ _ x L ltac:(lia))
       ltac:(lia) K I T (or_introl Born) ltac:(intros j J;apply V;lia)
       ltac:(intros j J;apply Grants;lia) _ Now).
     intros j J _. exact (StqFastTypeQBCpAge.later_branch _ _ _ _ _ _ _ j P ltac:(intros t1 Z1;apply D;lia) Br ltac:(lia)).
Qed.
End PipelineLoadHeldMmYoung.
