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
 HumaDutNpcDeepStaTlbCompete HumaDutNpcDeepStaTlbOpen HumaDutNpcDeepStaTlbRank HumaDutNpcDeepStaTlbDirect HumaDutPriority HumaDutStqFastTypeQIdentity HumaDutFrame HumaDutStqFastTypeQBPort
 HumaDutStqFastTypeQBTarget HumaDutStqWrite HumaDutStq HumaDutBus.
Module NpcDeepStaTlbDistinct.
Import Frame StqFastTypeQBPayload StqFastTypeQBPayloadAge NpcDeepStaTlbCompete.
Lemma same init env s j i a b t l:
 DutTrace.legal init env s (S j) -> Priority.event (env j) (env (S j)) (fst(s j)) i ->
 StqFastTypeQPlain.no_atomic s j -> span env s j i a b ->
 (a<t<j)%nat -> (l<3)%nat -> request (fst(s t)) l ->
 let q:=slot (fst(s t)) l in StqFastTypeQIdentity.stored (fst(s t)) q=rob s j i -> q=qid s j i.
Proof.
 intros L E N B U I V q M.
 pose proof (DutEdge.previous _ _ _ _ L) as J.
 pose proof (MatchPath.earlier _ _ _ _ t J ltac:(lia)) as D.
 destruct (Frame.at_edge _ _ _ _ D) as [d H].
 assert (Q:0<=q<64).
 { assert (P:StqFastTypeQBTarget.valid_p (port l)).
   { destruct StqFastTypeQBTarget.pins as [P [R T]].
     destruct l as [|[|[|l]]];[exact P|exact R|exact T|lia]. }
   exact (proj1 (StqWrite.full _ _ H _ 6 ltac:(lia) (proj1 P))). }
 pose proof (contains _ _ _ _ H Q I V eq_refl) as C.
 destruct (proj1 (decoder _ _ (port l) _ H Q ltac:(destruct l as [|[|[|l]]];[now left|now right;left|now right;right|lia])) C) as [W _].
 assert (X:NpcDeepStaTlbOrigin.detail env s t (slot (fst(s t)) l)
             (StqStaRequest.request_at env s t (NpcDeepStaTlbLane.path_at l))).
 { destruct l as [|[|[|l]]].
   - exact (NpcDeepStaTlbOrigin.chosen_detail _ _ _ _ D StqFastTypeQBPort.t0 (or_introl eq_refl) W).
   - exact (NpcDeepStaTlbOrigin.chosen_detail _ _ _ _ D StqFastTypeQBPort.t1 (or_intror (or_introl eq_refl)) W).
   - exact (NpcDeepStaTlbOrigin.chosen_detail _ _ _ _ D StqFastTypeQBPort.t2 (or_intror (or_intror eq_refl)) W).
   - lia. }
 fold q in X. destruct X as [[_ [F [[Live Pf] _]]]|(z&A&S&G&_)].
 - pose proof (proj1 (proj1 (proj2 (proj1 (proj1 B))) t ltac:(lia))) as R.
   pose proof (NpcDeepStaTlbOpen.opened _ _ _ t q D ltac:(intros u k T;apply N;lia)
     ltac:(lia) R Q Live Pf F) as K.
   exact (NpcDeepStaTlbRank.open_row _ _ _ _ _ _ _ L E N B t ltac:(lia) q Q K M).
 - destruct (NpcDeepStaTlbRouteVA.hit _ _ _ _ _ _ D A S G) as [P Y].
   destruct t as [|t];[lia|].
   exact (NpcDeepStaTlbDirect.only _ _ _ _ _ _ _ t _ _ J N B ltac:(lia) Q P Y M).
Qed.
End NpcDeepStaTlbDistinct.
