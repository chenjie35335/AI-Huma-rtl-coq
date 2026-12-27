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
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutCsrPathIqOrdered HumaDutStqFastTypeQPlain.

From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutCsrPathIqOrdered HumaDutCsrPathIqRatAlign
 HumaDutStqFastTypeQBHeldOnceEdge HumaDutStqFastTypeQPlain HumaDutWbRobNonzero.
From Huma Require Import HumaDutStqDataVersion.

From Huma Require Import HumaDutRobDonePhysical.
From Huma Require Import HumaDutEdge HumaDutRobDoneSpan HumaDutPriority.

From Huma Require Import HumaDutFrontRetired HumaDutBus HumaDutLoadCore.
From Huma Require Import HumaDutCsrPathIqRatFlow HumaDutStqFastTypeQBHeldQuiet.
From Huma Require Import HumaDutGuard HumaDutStqFastTypeQBWakeBus HumaDutNpcDeepLdIqVersion
 HumaDutNpcDeepLdIqWakeRules HumaDutNpcDeepLdIqWakeRat HumaDutNpcDeepLdIqWakeHistory
 HumaDutStqFastTypeQBWakeDemand HumaDutWbRobEdge HumaDutGprIqGrant HumaDutCsrPathIqSrcRead
 HumaDutCsrPathIqOperandMask HumaDutMatchExtract HumaDutReadZero.
Module NpcDeepLdIqWakeLaunch.
Import Bus LoadLogic WbRobRetained StqDataVersion NpcDeepLdIqVersion NpcDeepLdIqWakeRules.
Lemma exposed init env s t m k arg b :
 DutTrace.legal init env s k -> (m<8)%nat ->
 (forall q,(S t<=q<k)%nat -> flag (fst(s q)) PhysicalGuard.running=true) ->
 GprIqGrant.route s t m k arg ->
 MatchExtract.cut (word (fst(s k)) arg) (NpcDeepLdIqWakeHistory.en b) 1=1 ->
 let a:=MatchExtract.cut (word (fst(s k)) arg) (NpcDeepLdIqWakeHistory.tagoff b) 7 in
 let st:=fst(s(S t)) in
 a=word st (source b m) /\
 ((StqFastTypeQBWakeDemand.old st (entry b m)=false /\
  (StqFastTypeQBWakeDemand.asleep st a=false \/ flag st (ReadZero.id (StqFastTypeQBWakeDemand.pulse (entry b m)))=true)) \/
  exists q,(S t<=q<k)%nat /\ StqFastTypeQBWakeBus.awakened (fst(s q)) a=true).
Proof.
 intros L M R G V a st.
 destruct (CsrPathIqSrcRead.issued _ _ _ _ _ _ _ L M R G) as (T1&T2&U1&U2).
 assert (T:a=word st (source b m)) by (destruct b;[exact T2|exact T1]).
 split;[exact T|].
 destruct (NpcDeepLdIqWakeHistory.issued _ _ _ _ _ _ _ b L M R G V) as [B|B];[left|now right].
 assert (J:(S t<k)%nat) by (destruct G as (?&?&?&[J _]&_);lia).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d H]. fold st in H.
 rewrite T. apply (enabled _ _ b _ H M);[|exact B].
 destruct (pins b m M) as (_&X&_). rewrite X.
 pose proof (CsrPathIqOperandMask.select _ _ _ H M) as D.
 assert (P:(if b then snd else fst) (CsrPathIqOperandMask.read st m)=1).
 { destruct b;[exact (eq_trans (eq_sym U2) V)|exact (eq_trans (eq_sym U1) V)]. }
 rewrite D in P. unfold CsrPathIqOperandMask.enabled in P.
 destruct (CsrPathIqOperandMask.clear _) eqn:E;[destruct b;discriminate|].
 unfold used,flag. destruct b; cbn [fst snd] in P;destruct (_ =? _) eqn:F;try reflexivity;discriminate.
Qed.
Theorem fresh init env s j i t m b r n :
 DutTrace.legal init env s (S j) -> Priority.event (env j) (env(S j)) (fst(s j)) i ->
 (i<8)%nat -> StqFastTypeQPlain.no_atomic s (S j) ->
 WbRobNonzero.allocated_lane s j (RobPhysical.index (fst(s j)) i) t m ->
 0<r<32 ->
 let a:=snd (version (fst(s j)) j i r) in
 StqFastTypeQBWakeDemand.old (fst(s(S t))) (entry b m)=false ->
 word (fst(s(S t))) (source b m)=a ->
 StqFastTypeQBHeldOnceEdge.has (fst(s(S(S t)))) a n ->
 WbRobEdge.replaced (fst(s(S t))) n=false.
Proof.
 intros L E I N D R a Y X [A Eq].
 apply not_true_iff_false. intro B.
 pose proof (proj1 (proj1 D)) as M.
 pose proof (DutEdge.previous _ _ _ _ L) as Lj.
 destruct (Frame.at_edge _ _ _ _ Lj) as [d H].
 assert (P:CsrPathIqOrdered.retired s j i)
   by (split;[lia|exact (proj1 (proj2 (RobSpan.spec _ _ H) i) (proj2 (proj2 E)))]).
 assert (V:CsrPathIqRatFlow.read s j i r=a).
 { unfold a. clear -Lj I R M. destruct j;[lia|]. exact (CsrPathIqRatAlign.version _ _ _ _ _ r Lj I R). }
 refine (NpcDeepLdIqWakeRat.clean init env s (S j) j i t m (S(S t)) n b L N
   (FrontRetired.pending _ _ _ _ L N) ltac:(lia) _ P (generation init env s j i t m L E I N D)
   A _ Y (eq_trans X (eq_sym Eq)) j ltac:(lia) i r ltac:(lia) ltac:(intros;lia) R (eq_trans Eq (eq_sym V))).
 - intros p Q. apply StqFastTypeQBHeldQuiet.rst. exact (power init env s j i t m L E I N D p ltac:(lia)).
 - intros u l [[Q [_ Z]] _]. destruct (Nat.eq_dec t u) as [W|W];[lia|]. specialize (Z (S t) ltac:(lia)). congruence.
Qed.
End NpcDeepLdIqWakeLaunch.
