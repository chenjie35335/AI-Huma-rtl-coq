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
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import ReadZero LoadLogic.

From Huma Require Import HumaDutPipelineWriteValid.
Import PipelineWriteValid.
From Huma Require Import HumaDutPipelineRetryPins.
From Huma Require Import HumaDutPipelineRetryEntry.
Import PipelineRetryPins PipelineRetryEntry.
From Huma Require Import HumaDutPipelineRetryRoute.

From Huma Require Import HumaDutPipelineRetryLatch HumaDutMatchDecodeBus.

From Huma Require Import HumaDutPipelineEpochAllow HumaDutPipelineEpochQueue
 HumaDutPipelineRetryPrior HumaDutPipelineRetryLower HumaDutPipelineRetryWho
 HumaDutPipelineRetryBank HumaDutPipelineWriteQuota HumaDutPipelineWriteRoute HumaDutStq.

Module PipelineEpochPressure.
Definition open_slot st i:=fresh st i=false /\ no_block st i.
Definition rival st aft i:=PipelineRetryLower.ready_key st i /\ PipelineRetryEntry.issue aft i=true /\
 exists n,PipelineRetryLower.loses st i n /\ pending st (PipelineRetryPins.other i n)=true.
Definition denied (s:nat->IFF) t i:=
 let st:=fst(s t) in let aft:=fst(s(S t)) in PipelineRetryWho.hazard st aft i \/ rival st aft i.
Lemma attempt init env s j i:
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat -> MatchDecodeBus.powered (env j)=true ->
 pending (fst(s j)) i=true -> pending (fst(s(S j))) i=true ->
 open_slot (fst(s j)) i \/ waiting (fst(s(S j))) i=true.
Proof.
 intros L I P A B.
 destruct (fresh (fst(s j)) i) eqn:F.
 - right;exact (PipelineEpochQueue.collision _ _ _ _ _ L I P F A).
 - destruct (waiting (fst(s(S j))) i) eqn:W;[now right|left]. split;[exact F|].
   unfold pending in B. rewrite W in B. cbn [orb] in B.
   pose proof (proj1 (PipelineRetryLatch.conflict _ _ _ _ _ L I B)) as E.
   destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
   destruct (PipelineRetryRoute.selection _ _ H _ I) as (_&_&_&U).
   rewrite U in E. unfold PipelineRetryRoute.new_,PipelineRetryRoute.old,PipelineRetryRoute.open_ in E.
   unfold no_block. destruct (flag (fst(s j)) (id (blocked (lane i)))) eqn:Z;[|reflexivity].
   rewrite F in E. discriminate E.
Qed.
Lemma blocked_by init env s j i:
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat -> open_slot (fst(s j)) i ->
 pending (fst(s(S j))) i=true -> denied s j i.
Proof.
 intros L I [F O] P. unfold pending in P.
 rewrite (PipelineRetryLatch.ready _ _ _ _ i L I O F) in P. cbn [orb] in P.
 destruct (PipelineRetryLatch.conflict _ _ _ _ _ L I P) as [R G].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d D].
 destruct (PipelineRetryLower.cause _ _ D _ I F R G) as [X [Y|[n Z]]].
 - left. exact (conj (conj X (conj Y P)) (PipelineRetryBank.matching _ _ D i I Y)).
 - right. split;[exact X|]. split;[exact P|]. exists n. split;[exact Z|].
   pose proof (proj1 (proj2 Z)).
   exact (PipelineRetryLower.actual _ _ D (PipelineRetryPins.other i n) ltac:(lia) (proj2 (proj2 (proj2 (proj2 Z))))).
Qed.
Lemma waiting_old init env s j i:
 DutTrace.legal init env s j -> (14<=i<18)%nat -> waiting (fst(s j)) i=true ->
 fresh (fst(s j)) i=false \/ i=17%nat /\ PipelineWriteQuota.traffic s j.
Proof.
 intros L I A. destruct (fresh (fst(s j)) i) eqn:F;[right|now left].
 destruct (Stq.on_trace _ _ _ _ L) as [d [H R]].
 assert (X:~ (i=17%nat -> flag (fst(s j)) 177400=false))
  by (intro C;rewrite (PipelineEpochAllow.free _ _ _ H I C F) in A;discriminate).
 assert (B:i=17%nat) by (destruct (Nat.eq_dec i 17%nat);[auto|exfalso;apply X;congruence]).
 assert (V:flag (fst(s j)) 177400=true) by (destruct (flag _ _) eqn:J;[auto|exfalso;apply X;auto]).
 exact (conj B (conj V (PipelineWriteRoute.outcome _ _ H R V))).
Qed.
Definition pressure (s:nat->IFF) t i:=denied s t i \/ (i=17%nat /\ PipelineWriteQuota.traffic s t).
Theorem three init env s j i:
 DutTrace.legal init env s (S(S(S j))) -> (14<=i<18)%nat ->
 MatchDecodeBus.powered (env j)=true -> MatchDecodeBus.powered (env (S j))=true ->
 (forall t,(j<=t<=S(S(S j)))%nat -> pending (fst(s t)) i=true) ->
 exists t,(j<=t<j+3)%nat /\ pressure s t i.
Proof.
 intros L I A B P. pose proof (DutEdge.previous _ _ _ _ L) as M.
 pose proof (DutEdge.previous _ _ _ _ M) as R.
 destruct (attempt _ _ _ _ _ R I A (P j ltac:(lia)) (P (S j) ltac:(lia))) as [O|W].
 { exists j. split;[lia|left]. exact (blocked_by _ _ _ _ _ R I O (P (S j) ltac:(lia))). }
 destruct (waiting_old _ _ _ _ _ R I W) as [F|U];[|exists (S j);split;[lia|right;exact U]].
 destruct (attempt _ _ _ _ _ M I B (P (S j) ltac:(lia)) (P (S(S j)) ltac:(lia))) as [O|V].
 { exists (S j). split;[lia|left]. exact (blocked_by _ _ _ _ _ M I O (P (S(S j)) ltac:(lia))). }
 exists (S(S j)). split;[lia|].
 destruct (waiting_old _ _ _ _ _ M I V) as [G|Y];[left|right;exact Y].
 pose proof (PipelineRetryPrior.blocked_by_new _ _ _ _ i M I (P (S(S j)) ltac:(lia)) F) as Z.
 exact (blocked_by _ _ _ _ _ L I (conj G Z) (P (S(S(S j))) ltac:(lia))).
Qed.
End PipelineEpochPressure.
