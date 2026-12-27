From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore.
Import Bus LoadLogic.

From Huma Require Import HumaDutMatchDecodeBus HumaDutRobDoneHistory.

From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchPath.

From Huma Require Import HumaDutRobDoneCapacity.

From Huma Require Import HumaDutStqFastTypeQREdge.

From Huma Require Import HumaDutStqFastTypeQBBirth .

From Huma Require Import HumaDutStqFastTypeQBOrigin HumaDutStqFastTypeQBTime
 HumaDutStqFastTypeQBPrefix.
From Huma Require Import HumaDutStqFastTypeQBSpan.
From Huma Require Import HumaDutStqFastTypeQBKeep .

From Huma Require Import HumaDutStqFastTypeQBSelection HumaDutStqFastTypeQBSlots.

From Huma Require Import HumaDutStqFastTypeQBCpOlder HumaDutRobDoneCapacity.
From Huma Require Import HumaDutStqFastTypeQBCpAge HumaDutStqFastTypeQBUnited HumaDutRobDoneCapacity.
Module StqFastTypeQBReleaseSpan.
Import StqFastTypeQBBirth MatchPipeEdge MatchDecodeBus StqFastTypeQBOrigin StqFastTypeQBTime
 StqFastTypeQBPrefix StqFastTypeQBCpOlder StqFastTypeQBKeep StqFastTypeQBCpAge StqFastTypeQBUnited.
Lemma running start env s j n a b r x :
 DutTrace.legal start env s j -> branch env s j n a b ->
 rename_time env s a=Some r -> (r<=x<j)%nat -> DutTrace.signal (env x) reset_n_id 1 1.
Proof.
 intros L [[A [C _]] [I _]] T X. destruct (Nat.lt_ge_cases x a) as [Y|Y].
 - pose proof (MatchPath.earlier _ _ _ _ a L ltac:(lia)) as J.
   pose proof (StqFastTypeQREdge.positive _ _ _ _ J (proj1 (C a ltac:(lia)))) as A0.
   pose proof (proj1 (StqFastTypeQBSpan.dispatch_safe _ _ _ _ _ _ J A0 I T x ltac:(lia))) as P.
   destruct (RobCapacity.reset_value _ _ _ _ (MatchPath.earlier _ _ _ _ x L ltac:(lia))) as [[|] R];[exact R|].
   destruct R as [_ E]. change (sfind 2 (env x)=value 1 0) in E. unfold powered,flag,word in P. rewrite E in P. discriminate.
 - exact (proj1 (C x ltac:(lia))).
Qed.
Lemma live start env s j n a b r k x :
 DutTrace.legal start env s j -> RobHistory.redirects env s j -> grants env s j ->
 branch env s j n a b -> rename_time env s a=Some r -> tag (fst (s r)) b k=true ->
 0<=k<32 -> (r<x<=j)%nat -> quiet s k r x -> now (fst (s x)) k=true.
Proof.
 intros L D G B R E K X V. destruct (proj1 B) as [A [C _]]. pose proof (proj1 (proj2 B)) as I.
 pose proof (MatchPath.earlier _ _ _ _ a L ltac:(lia)) as J.
 pose proof (StqFastTypeQREdge.positive _ _ _ _ J (proj1 (C a ltac:(lia)))) as A0.
 destruct (dispatch _ _ _ _ _ J A0 I) as (v&W&T&P&U). rewrite R in W. inversion W;subst v.
 pose proof (StqFastTypeQBSpan.dispatch_safe _ _ _ _ _ _ J A0 I R) as S0.
 pose proof (installed _ _ _ _ _ _ (MatchPath.earlier _ _ _ _ (S r) L ltac:(lia))
  (proj1 I) K P U (V r ltac:(lia)) (or_intror E)) as O.
 apply (persist _ _ _ x (S r) k (MatchPath.earlier _ _ _ _ x L ltac:(lia)) ltac:(lia) K O).
 - intros z Z;apply V;lia.
 - intros z Z On. split;[exact (power _ (running _ _ _ _ _ _ _ _ z L B R ltac:(lia)))|].
   destruct (Nat.lt_ge_cases z a) as [Y|Y].
   + destruct (S0 z ltac:(lia)) as [_ [F M]]. split;[exact F|rewrite M;discriminate].
   + exact (older start env s z a b r k (MatchPath.earlier _ _ _ _ z L ltac:(lia))
      ltac:(lia) K I R (or_intror E) ltac:(intros y Y1;apply V;lia)
      ltac:(intros y Y1;apply G;lia)
      ltac:(intros y Y1 _;exact (later_branch _ _ _ _ _ _ _ y L D B ltac:(lia))) On).
Qed.
Theorem excludes start env s j n a b r k x i :
 DutTrace.legal start env s j -> RobHistory.redirects env s j -> grants env s j ->
 branch env s j n a b -> rename_time env s a=Some r -> tag (fst (s r)) b k=true ->
 0<=k<32 -> (r<x<=j)%nat -> quiet s k r x -> (i<8)%nat -> tag (fst (s x)) i k=true -> False.
Proof.
 intros L D G B R E K X V I W. pose proof (live _ _ _ _ _ _ _ _ _ _ L D G B R E K X V) as N.
 destruct x;[lia|]. pose proof (MatchPath.earlier _ _ _ _ (S x) L ltac:(lia)) as J.
 destruct (Frame.at_edge _ _ _ _ J) as [d H].
 rewrite (StqFastTypeQBSlots.exclusive _ _ _ _ _ J K (StqFastTypeQBSelection.free_tag H _ _ I K W)) in N. discriminate.
Qed.
End StqFastTypeQBReleaseSpan.
