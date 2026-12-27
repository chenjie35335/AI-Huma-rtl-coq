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
From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutStqFastTypeQBUnited HumaDutNpcDeepTagUnited HumaDutNpcDeepTagLabel
 HumaDutStqFastTypeQBBirth HumaDutStqFastTypeQPlain HumaDutStqFastTypeQREdge.
From Huma Require Import HumaDutCsrPathIqLabel HumaDutStqFastTypeQBCpStable
 HumaDutStqFastTypeQBOrigin HumaDutCsrPathIqVersionRestore HumaDutStqFastTypeQBSpan
 HumaDutStqFastTypeQBDSample HumaDutStqFastTypeQBSelection HumaDutStqFastTypeQBNonzero
 HumaDutStqFastTypeQBKeep HumaDutMatchPipeEdge HumaDutPc.
Module CsrPathIqCheckpoint.
Import WbRobRetained StqFastTypeQBBirth StqFastTypeQBDSample.
Theorem saved init env s j:
 DutTrace.legal init env s (S j) ->
 StqFastTypeQPlain.no_atomic s (S j) -> StqFastTypeQBUnited.pending env s (S j) ->
 (0<j)%nat -> DutTrace.signal (env j) reset_n_id 1 1 -> flag (fst(s j)) 236994=true ->
 exists a b r t, branch env s j (slot (fst(s j))) a b /\ sampling env s a b r t /\
   CsrPathIqVersionRestore.saved env s j t (7-b)%nat.
Proof.
 intros L N A J P F. pose proof (DutEdge.previous _ _ _ _ L) as K.
 destruct (NpcDeepTagUnited.maintained _ _ _ _ L N A) as (D&_&Gr).
 destruct (StqFastTypeQBBirth.origin _ _ _ _ L P D F) as (a&b&B).
 assert (N0:StqFastTypeQPlain.no_atomic s j) by (intros t m T;apply N;lia).
 destruct (NpcDeepTagUnited.shared _ _ _ _ K N0 ltac:(intros t T;apply A;lia)) as (D0&Q&_&R).
 destruct (NpcDeepTagLabel.assigned _ _ _ _ _ _ K D0 N0 Q R F B) as [E Br].
 pose proof (proj1 (A j ltac:(lia) F a b B)) as Ty.
 pose proof B as [[Y [G _]] [I _]].
 pose proof (prefix _ _ _ _ a L ltac:(lia)) as U.
 pose proof (StqFastTypeQREdge.positive _ _ _ _ U (proj1 (G a ltac:(lia)))) as Pos.
 destruct (StqFastTypeQBOrigin.dispatch _ _ _ _ _ U Pos I) as (r&T&V&Pow&C).
 destruct (held _ _ _ _ _ _ U (proj1 I) T) as (t&S0&_).
 pose proof (proj1 (StqFastTypeQBCpStable.resolve _ _ _ _ K (Gr j ltac:(lia)) F a b B r T C)) as X.
 destruct (Frame.at_edge _ _ _ _ K) as [d H].
 assert (M:0<=label (fst(s j))<32) by exact (proj1 (PhysicalPc.get d _ H 236989 5 849 1017 ltac:(vm_compute;auto))).
 assert (Z:0<label (fst(s j))<32).
 { destruct (Z.eq_dec (label (fst(s j))) 0) as [Zero|W];[|lia].
   pose proof (prefix _ _ _ _ r U ltac:(lia)) as Lr. destruct (Frame.at_edge _ _ _ _ Lr) as [e O].
   pose proof (proj2 (proj1 (proj2 (proj2 X)) b (proj1 I)) eq_refl) as Tag.
   pose proof (StqFastTypeQBSelection.free_tag O _ _ (proj1 I) M Tag) as Free.
   rewrite Zero in Free. destruct r;[rewrite (MatchPipeEdge.begin_reset _ _ _ _ L) in Pow;discriminate|].
   rewrite (StqFastTypeQBNonzero.reserved _ _ _ _ Lr) in Free. discriminate. }
 exists a,b,r,t. split;[exact B|]. split;[exact S0|].
 apply (CsrPathIqLabel.owner _ _ _ _ _ _ _ _ K Z X Y I Br Ty E S0).
 intros u W. destruct (Nat.lt_ge_cases u a).
 - pose proof (proj1 S0) as W0. exact (proj1 (StqFastTypeQBSpan.dispatch_safe _ _ _ _ _ _ U Pos I T u ltac:(lia))).
 - exact (StqFastTypeQBKeep.power _ (proj1 (G u ltac:(lia)))).
Qed.
End CsrPathIqCheckpoint.
