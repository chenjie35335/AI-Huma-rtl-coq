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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import LoadLogic ReadZero.

From Huma Require Import HumaDutGprIqStage.

From Huma Require Import HumaDutNpcDeepLdIqWakePins HumaDutNpcDeepLdIqWakeEdge.
From Huma Require Import HumaDutStqFastTypeQBWakeCsrReady HumaDutReadRoute HumaDutMatchDecodeBus.
Module PipelineHeldWait.
Import GprIqStage NpcDeepLdIqWakePins NpcDeepLdIqWakeEdge.
Lemma clear d st b : observed d st ->
 (waiting b st O || flag st (id (cancel (line b O))))=waiting b st O.
Proof.
 intro H. rewrite <- (ReadRoute.bit_value _ _ _ _ (state b d st O H ltac:(lia))).
 destruct b;[exact (ReadRoute.bit_value _ _ _ _ (StqFastTypeQBWakeCsrReady.operand2 H))|
 exact (ReadRoute.bit_value _ _ _ _ (StqFastTypeQBWakeCsrReady.operand1 H))].
Qed.
Lemma held init env s j t b :
 DutTrace.legal init env s j -> (S t<j)%nat ->
 (forall q,(S t<q<j)%nat -> active (fst(s q)) O=false) ->
 (forall q,(S t<=q<j)%nat -> MatchDecodeBus.powered (env q)=true) ->
 active (fst(s(S t))) O=true -> waiting b (fst(s j)) O=true ->
 incoming b (fst(s(S t))) O=true.
Proof.
 induction j as [|j IH];intros L T A R P W;[lia|].
 rewrite (edge b init env s j O L ltac:(lia) (R j ltac:(lia))) in W.
 destruct (Nat.eq_dec j (S t)) as [->|X];[rewrite P in W;exact W|].
 pose proof (DutEdge.previous _ _ _ _ L) as Q.
 destruct (Frame.at_edge _ _ _ _ Q) as [d H].
 rewrite (A j ltac:(lia)),(clear d _ b H) in W.
 exact (IH Q ltac:(lia) ltac:(intros;apply A;lia) ltac:(intros;apply R;lia) P (proj1 (andb_prop _ _ W))).
Qed.
End PipelineHeldWait.
