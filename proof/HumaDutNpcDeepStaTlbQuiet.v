From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutStqStaRequest.

From Huma Require Import HumaDutStqStaHistory HumaDutStqStaStage HumaDutStqStaFields.
From Huma Require Import HumaDutNpcDeepStaTlbLane.
From Huma Require Import HumaDutStqFastTypeQBPayload
 HumaDutStqFastTypeQBPayloadAge HumaDutStqFastTypeQBPayloadRoutes HumaDutStqFastTypeQBSingleControl
 HumaDutStqFastTypeQBSingleUnique HumaDutStqFastTypeQBSingleClosed HumaDutStqFastTypeQPlain
 HumaDutFrontRetired HumaDutNpcDeepStaTlbStore HumaDutMatchPath.
From Huma Require Import HumaDutStqFastTypeQBPayloadReady HumaDutStqFastTypeQBPayloadValid
 HumaDutStqFastTypeQBPayloadFault HumaDutStqStaResult HumaDutNpcDeepStaTlbMode HumaDutSqNextControl HumaDutEdge HumaDutStqUpdate.
From Huma Require Import HumaDutNpcDeepStaTlbFinished HumaDutNpcDeepStaTlbOrigin HumaDutNpcDeepStaTlbRouteVA
 HumaDutNpcDeepStaTlbCompete HumaDutNpcDeepStaTlbVaddr HumaDutFrame HumaDutStqFastTypeQBPort
 HumaDutStqFastTypeQBTarget HumaDutStqWrite HumaDutStq HumaDutBus.
Module NpcDeepStaTlbQuiet.
Import Frame StqFastTypeQBPayload StqFastTypeQBPayloadAge NpcDeepStaTlbCompete.
Lemma none init env s j i a b m p k n:
 DutTrace.legal init env s j -> span env s j i a b -> last (sta env s j i) a j m p ->
 (S m<=k<j)%nat -> NpcDeepStaTlbStore.selected env s j i k n ->
 forall t l,(k<t<j)%nat -> (l<3)%nat -> request (fst(s t)) l -> slot (fst(s t)) l<>qid s j i.
Proof.
 intros L B M R Y t l U I V T.
 pose proof (MatchPath.earlier _ _ _ _ t L ltac:(lia)) as D.
 destruct (Frame.at_edge _ _ _ _ D) as [d H].
 pose proof (proj1 (held _ _ _ _ _ _ _ L B)) as Q. change (0<=qid s j i<64) in Q.
 pose proof (contains _ _ _ _ H Q I V T) as C.
 destruct (proj1 (decoder _ _ (port l) _ H Q ltac:(destruct l as [|[|[|l]]];[now left|now right;left|now right;right|lia])) C) as [W _].
 assert (X:NpcDeepStaTlbOrigin.detail env s t (slot (fst(s t)) l)
             (StqStaRequest.request_at env s t (NpcDeepStaTlbLane.path_at l))).
 { destruct l as [|[|[|l]]].
   - exact (NpcDeepStaTlbOrigin.chosen_detail _ _ _ _ D StqFastTypeQBPort.t0 (or_introl eq_refl) W).
   - exact (NpcDeepStaTlbOrigin.chosen_detail _ _ _ _ D StqFastTypeQBPort.t1 (or_intror (or_introl eq_refl)) W).
   - exact (NpcDeepStaTlbOrigin.chosen_detail _ _ _ _ D StqFastTypeQBPort.t2 (or_intror (or_intror eq_refl)) W).
   - lia. }
 rewrite T in X. destruct X as [[_ [F _]]|(z&A&S&G&_)].
 - exact (Bool.diff_true_false (eq_trans (eq_sym (NpcDeepStaTlbFinished.retained _ _ _ _ _ _ _ _ _ _ _ L B M R Y t ltac:(lia))) F)).
 - destruct (NpcDeepStaTlbRouteVA.hit _ _ _ _ _ _ D A S G) as [P E].
   exact (NpcDeepStaTlbVaddr.active _ _ _ _ _ P E (proj2 (proj2 M) t ltac:(lia))).
Qed.
End NpcDeepStaTlbQuiet.
