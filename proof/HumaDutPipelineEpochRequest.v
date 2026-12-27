From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutPipelineWriteDcl.

From Huma Require Import HumaDutPipelineWritePort.
Import PipelineWritePort.
From Huma Require Import HumaDutPipelineWriteReq.
Import PipelineWriteReq.

From Huma Require Import HumaDutPipelineWriteAgain.
From Huma Require Import HumaDutPipelineWriteFeedback.
Import PipelineWriteFeedback.

From Huma Require Import HumaDutPipelineWriteHistory HumaDutLdOwnerRead HumaDutPipelineWriteFault
 HumaDutNpcDeepLdIqS2Address HumaDutNpcDeepLdIqS2Capture.
Import NpcDeepLdIqS2Address NpcDeepLdIqS2Capture.

From Huma Require Import HumaDutPipelineWriteStamp HumaDutPipelineWriteStampTrail HumaDutPipelineWritePower HumaDutPipelineWriteContest.
From Huma Require Import HumaDutPipelineRetryEntry HumaDutPipelineRetryCause HumaDutWbRobRetained HumaDutPipelineWriteCache.

From Huma Require Import HumaDutPipelineWriteStampSource HumaDutPipelineEpochCount HumaDutPipelineWriteRsPins HumaDutPipelineEpochStep.
Module PipelineEpochRequest.
Import PipelineWriteHistory PipelineWriteStamp PipelineWriteStampTrail PipelineWriteContest PipelineWriteStampSource PipelineEpochCount.
Definition routed env s q j i k:=trail s i q k (S j) /\ claimed env s i q k /\
 flag (fst(s(Nat.pred k))) (id (gate (row i)))=true /\ request (fst(s j)) i=physical (fst(s k)) i.
Definition fresh s q j k:=age s q k=age s q (S j).
Lemma route init env s j i q:DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 PipelineWriteDcl.returned (fst(s(S j))) q i ->
 exists k,routed env s q j i k /\ tracked s q j i k /\
 age s q k=pick (fst(s(S j))) 4 (PipelineWriteRsPins.stamp i).
Proof.
 intros L I R.
 destruct (PipelineWritePort.previous _ _ _ _ _ _ L I R) as [A P].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (conj (conj (PipelineWriteAgain.active _ _ _ H I A) P)
   (conj (proj1 (requested _ _ _ _ _ _ L I P)) (stamp _ _ _ _ _ _ L I R))) as X.
 destruct (back_issue _ _ _ _ _ _ _ _ (S j) L I ltac:(lia) (or_introl (conj X (fun U:(S j<S j)%nat=>False_rect _ (Nat.lt_irrefl (S j) U))))) as (k&O&T&U&V&Z&G&W).
 assert (Y:trail s i q k (S j)).
 { split;[exact T|]. split;[exact U|].
   intros t J. destruct (W _ J) as [[D _]|[B [D _]]];[left;exact D|right;exact (conj (proj1 B) D)]. }
 exists k. split;[|split;[unfold tracked;rewrite V,Z;exact (conj O W)|exact Z]]. split;[exact Y|]. split.
 - destruct k as [|k];[lia|]. split;[lia|]. exact (conj (PipelineWritePower.powered _ _ _ _ _ _ _ L I R Y) U).
 - exact (conj G (eq_sym V)).
Qed.

Lemma latest env s q j i k:routed env s q j i k -> fresh s q j k -> source env s q j i k.
Proof. intros (T&C&G&X) A. exact (conj T (conj C (conj G (conj X A)))). Qed.
Lemma modular init env s h q a b:
 DutTrace.legal init env s h -> 0<=q<64 -> (0<a<=h /\ 0<b<=h)%nat ->
 (16|count s q a b) -> age s q a=age s q b.
Proof.
 intros L Q T [m M]. unfold count in M.
 assert (Z:forall j,(0<j<=h)%nat -> age s q j=(age s q 0+total s q j) mod 16).
 { intros j J. pose proof (WbRobRetained.prefix _ _ _ _ j L ltac:(lia)) as P.
   rewrite <- (congruent _ _ _ _ _ P Q).
   destruct j as [|j];[lia|]. unfold age. rewrite (PipelineEpochStep.step _ _ _ _ _ P Q),Z.mod_mod by lia. reflexivity. }
 rewrite (Z a ltac:(lia)),(Z b ltac:(lia)).
 replace (age s q 0+total s q b) with (age s q 0+total s q a + m*16) by lia.
 rewrite Z.mod_add by lia. reflexivity.
Qed.
End PipelineEpochRequest.
