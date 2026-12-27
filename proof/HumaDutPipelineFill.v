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
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutCapture HumaDutMatchDecodeBus HumaDutStqFastTypeQBHeldFeedback.

Import StqFastTypeQBHeldFeedback.
From Huma Require Import HumaDutPipelineRetryPins.

Import PipelineRetryPins.

From Huma Require Import HumaDutPipelineRetryCause.

From Huma Require Import HumaDutPipelineFillPins.
Import PipelineFillPins.
From Huma Require Import HumaDutPipelineFillView.
Import PipelineFillView.
From Huma Require Import HumaDutPipelineFillQueue HumaDutGprPermit.
Import PipelineFillQueue.
From Huma Require Import HumaDutPipelineFillDepth.
Module PipelineFill.
Import PipelineFillDepth.
Lemma bounded init env s j:DutTrace.legal init env s j -> (0<j)%nat -> 0<=cnt (fst(s j))<=8.
Proof.
 induction j as [|j IH];[lia|]. intros L J.
 destruct PipelineFillQueue.layout as (_&_&_&_&_&_&_&_&_&U&T&F).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H A]].
 pose proof (Capture.capture _ _ _ H A _ _ _ F) as K.
 destruct (MatchDecodeBus.reset _ _ _ _ P) as [e [G R]].
 change (cnt (fst(s(S j)))=word (fst(s j)) (id qff)) in K.
 rewrite (MatchDecodeBus.mask _ _ _ _ _ _ _ _ _ G R T ltac:(lia) (PhysicalPc.get _ _ G _ _ _ _ (width_of _ _ _ U))) in K.
 rewrite K. destruct (MatchDecodeBus.powered (env j)) eqn:V;[|lia].
 apply (update _ _ G). apply IH;[exact P|].
 destruct j;[rewrite (GprPermit.reset0 _ _ _ _ P) in V;discriminate V|lia].
Qed.
Lemma capacity init env s j:DutTrace.legal init env s j -> (0<j)%nat ->
 let st:=fst(s j) in word st 191938=0 <-> cnt st=8 /\ response st=false.
Proof.
 intros L J. cbv zeta. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (bounded _ _ _ _ L J) as C.
 rewrite (space _ _ H C). unfold left.
 destruct (response (fst(s j))), (cnt (fst(s j))=?0) eqn:K;
 [apply Z.eqb_eq in K|apply Z.eqb_neq in K|apply Z.eqb_eq in K|apply Z.eqb_neq in K];
 cbn [andb negb Z.b2z];intuition (try discriminate;lia).
Qed.
Lemma same d st:observed d st -> flag st 177695=true ->
 resident st /\ flag st 185496=true /\ flag st 177699=negb (flag st 185245).
Proof.
 intros H X. pose proof (ReadRoute.bit_value _ _ _ _ (matched _ _ H)) as A.
 rewrite X in A. symmetry in A. apply andb_true_iff in A as [A E]. apply andb_true_iff in A as [A B].
 split;[exact (conj A (proj1 (Z.eqb_eq _ _) E))|]. split;[exact B|].
 destruct incoming as (_&_&_&_&_&G&O&D0&_). destruct status as (_&_&_&_&_&_&OK).
 pose proof (logical _ _ H _ _ _ _ _ O (tap_bit _ _ H _ _ _ (width_of _ _ _ G)) (tap_bit _ _ H _ _ _ (width_of _ _ _ OK))) as T.
 pose proof (ReadRoute.bit_value _ _ _ _ (PipelineRetryCause.invert _ _ H _ _ _ D0 T)) as V.
 change (flag st 177699=negb (flag st 177695 && flag st 185245)) in V.
 rewrite X,andb_true_l in V. exact V.
Qed.
Theorem holds init env s j:DutTrace.legal init env s j -> (0<j)%nat ->
 let st:=fst(s j) in flag st 177697=true ->
 cnt st=8 /\ response st=false /\ flag st 185242=true /\ held st.
Proof.
 intros L J. cbv zeta. intro Y.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct incoming as (_&_&_&_&_&G&_&_&N&A&_). destruct status as (_&_&_&_&_&_&OK).
 destruct (high _ _ H _ _ (p 177696 279 613) A (width_of _ _ _ G) (width_of _ _ _ N) Y) as [S0 X].
 rewrite (ReadRoute.bit_value _ _ _ _ (PipelineRetryCause.invert _ _ H _ _ _ N (tap_bit _ _ H _ _ _ (width_of _ _ _ OK)))) in X.
 destruct (same _ _ H S0) as [R [B E]].
 assert (P:held (fst(s j))) by (split;[exact B|exact (eq_trans E X)]).
 destruct (stalled _ _ H P R) as [_ [D K]].
 destruct (proj1 (capacity _ _ _ _ L J) K) as [C V]. exact (conj C (conj V (conj D P))).
Qed.
Theorem released init env s j:DutTrace.legal init env s j -> (0<j)%nat ->
 let st:=fst(s j) in flag st 177695=true -> response st=true ->
 flag st 185245=true /\ flag st 177699=false.
Proof.
 intros L J. cbv zeta. intros X Y.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (same _ _ H X) as [R [B E]].
 destruct (flag (fst(s j)) 185245) eqn:Q;[exact (conj eq_refl E)|].
 destruct (stalled _ _ H (conj B E) R) as [_ [_ K]].
 pose proof (proj2 (proj1 (capacity _ _ _ _ L J) K)) as V. congruence.
Qed.
End PipelineFill.
