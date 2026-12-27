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
From Huma Require Import HumaDutFrame.
Import Frame.
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutLoadCore.

Import LoadLogic.

From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutRetire.

From Huma Require Import HumaDutReadZero.

From Huma Require Import HumaDutExLoadMux.
From Huma Require Import HumaDutLdOwnerUpdate.
From Huma Require Import HumaDutNpcDeepLdState HumaDutNpcDeepLdFlush.

From Huma Require Import HumaDutNpcDeepLdKeep HumaDutNpcDeepLdIqLsuBack HumaDutNpcDeepLdIqRpPipe
 HumaDutNpcDeepLdIqRpKill HumaDutPipelineRpPins HumaDutPipelineRpFlops.
From Huma Require Import HumaDutNpcDeepLdIqRpLive HumaDutPipelineRpNext HumaDutPipelineRpUnique
 HumaDutPipelineRpMux HumaDutPipelineAgState HumaDutPipelineL1Unique HumaDutStqFastTypeQPlain
 HumaDutNpcDeepLdIqRpSelo HumaDutNpcDeepLdIqRpLaunch HumaDutNpcDeepLdIqRpSelect HumaDutNpcDeepLifeWait.
Module NpcDeepLdIqRpResident.
Import ReadZero NpcDeepLdIqRpLive PipelineRpPins PipelineRpFlops PipelineRpNext PipelineRpUnique NpcDeepLdKeep.
Definition rows st:=forall i,(i<4)%nat -> resident st i -> live st (posn st i).
Lemma waiting st:rows st -> PipelineRpUnique.waiting st.
Proof. intros R i I A _ _ E. pose proof (proj1 (proj2 (R i I A))) as F. unfold state in F;congruence. Qed.
Lemma bypass init env s k q:
 DutTrace.legal init env s (S k) -> StqFastTypeQPlain.no_atomic s (S k) ->
 (0<k)%nat -> state (fst(s k)) q<>1 ->
 (forall i,(i<4)%nat -> resident (fst(s k)) i -> flag (fst(s k)) (id (consumed i))=true ->
  posn (fst(s k)) i<>q) -> NpcDeepLdIqRpPipe.vacant (fst(s(S k))) q.
Proof.
 intros L N K D G i I A E. destruct (PipelineL1Unique.source _ _ _ _ i L I A) as (u&U&X&_&B).
 destruct (lt_dec u 4) as [J|J].
 - destruct (PipelineL1Unique.agu _ _ J X) as [T Y].
   apply D. rewrite <- E,B,Y. exact (PipelineAgState.fresh _ _ _ _ _ L N K J T).
 - destruct (PipelineL1Unique.rp _ u ltac:(lia) X) as [T Y].
   destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
   destruct (replay _ _ (u-4)%nat H ltac:(lia) T) as [V [C _]].
   apply (G (u-4)%nat ltac:(lia) V C). rewrite <- E,B,Y. reflexivity.
Qed.
Lemma next_rows init env s k:
 DutTrace.legal init env s (S k) -> StqFastTypeQPlain.no_atomic s (S k) ->
 (0<k)%nat -> rows (fst(s k)) -> separate (fst(s k)) -> rows (fst(s(S k))).
Proof.
 intros L N K R D i I V.
 destruct (edge _ _ _ _ _ L I V) as [A T].
 destruct (ExLoadMux.frame _ _ _ _ (DutEdge.previous _ _ _ _ L)) as (d&H&P).
 set (st:=fst(s k)) in *. rewrite (address _ _ _ _ _ L I). fold st.
 destruct (take st i) eqn:F.
 - destruct (PipelineRpMux.decision _ _ i H I F) as (j&J&_&B&E).
   destruct (NpcDeepLdIqRpSelo.chosen_mask _ _ H _ I F) as [Q X].
   set (q:=word st (id (next_addr i))) in *.
   assert (M:state st q=5) by (rewrite E;exact (proj2 (NpcDeepLdIqRpSelect.ready _ _ H _ J B))).
   split;[exact Q|]. split.
   + assert (W:NpcDeepLdFlush.replay st q=true)
       by exact (NpcDeepLdIqRpLaunch.contains _ _ H q Q 3 i ltac:(lia) F X).
     rewrite (update _ _ _ _ _ L Q A). unfold NpcDeepLdFlush.value_in. fold st. now rewrite W.
   + apply (bypass _ _ _ _ _ L N K);fold st;[lia|].
     intros l U Z _ Eq. pose proof (proj1 (proj2 (R l U Z))). congruence.
 - destruct T as [T|T];[|congruence].
   destruct (carried _ _ _ H I T) as (B&C&G).
   destruct (R i I B) as (Q&Y&W).
   split;[exact Q|]. split.
   + rewrite (update _ _ _ _ _ L Q A). apply (protected_row d st _ H P (R i I B)).
     * destruct (LdOwnerUpdate.allocated st (posn st i)) eqn:J;[|reflexivity].
       pose proof (proj1 (proj1 (NpcDeepLdIqLsuBack.guards _ _ _ _ L N) k ltac:(lia)) _ Q J) as U.
       fold st in U. unfold NpcDeepLdState.busy in U. unfold state in Y. rewrite Y in U. discriminate.
     * now rewrite <-(NpcDeepLdIqRpKill.tested _ _ _ H I).
   + apply (bypass _ _ _ _ _ L N K);fold st;[lia|].
     intros l U Z G0 Eq. pose proof (D _ _ U I Z B Eq). subst l. congruence.
Qed.
Theorem maintained init env s k:
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k -> (0<k)%nat ->
 rows (fst(s k)) /\ separate (fst(s k)).
Proof.
 induction k as [|[|k] IH];intros L N K;[lia| |].
 - assert (T:forall i,(i<4)%nat -> resident (fst(s 1%nat)) i -> False).
   { intros i I B. pose proof (proj1 (edge _ _ _ _ i L I B)) as T.
     pose proof (NpcDeepLifeWait.power _ _ _ _ (DutEdge.previous _ _ _ _ L) T) as P.
     destruct L as (a1&a2&a3&a4&_&_&_&_&_&Z&_). discriminate (Retire.unique _ _ _ _ _ P Z). }
   split;[intros i I B|intros i l I J B];exact (False_rect _ (T i I B)).
 - destruct (IH (DutEdge.previous _ _ _ _ L) ltac:(intros a i X;apply N;lia) ltac:(lia)) as [R D].
   exact (conj (next_rows _ _ _ _ L N ltac:(lia) R D) (step _ _ _ _ L (waiting _ R) D)).
Qed.
Theorem position init env s k:
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k -> (0<k)%nat ->
 forall i,(i<4)%nat -> resident (fst(s k)) i -> state (fst(s k)) (posn (fst(s k)) i)=2.
Proof. intros L N K i I B. exact (proj1 (proj2 (proj1 (maintained _ _ _ _ L N K) i I B))). Qed.
End NpcDeepLdIqRpResident.
