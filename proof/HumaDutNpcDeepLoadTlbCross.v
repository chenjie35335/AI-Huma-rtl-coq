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
From Huma Require Import HumaDutNpcDeepLoadTlbClass HumaDutNpcDeepStaTlbPeek HumaDutNpcDeepStaTlbOwner HumaDutNpcDeepStaTlbPins
 HumaDutNpcDeepTagUnited HumaDutStqFastTypeQRProof HumaDutStqFastTypeQRing HumaDutStqFastTypeQBWidthHistory
 HumaDutStqFastTypeQIssue HumaDutWbRobEnqueue HumaDutWbRobEdge HumaDutRobDoneHistory HumaDutStqFastTypeQOrigin.
Module NpcDeepLoadTlbCross.
Import Frame StqFastTypeQBPayload StqFastTypeQBPayloadAge NpcDeepStaTlbCompete.
Lemma other init env s j n a t l:
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 WbRobEdge.replaced (fst(s a)) n=true -> RobHistory.continuous env s a j n ->
 NpcDeepLoadTlbClass.kind (fst(s a)) n ->
 (0<a /\ a<t<j)%nat -> (l<3)%nat -> request (fst(s t)) l ->
 Bus.pick (fst(s t)) 7 (NpcDeepStaTlbPins.rob (NpcDeepStaTlbOwner.lane_at l))<>Z.of_nat n.
Proof.
 intros J N B C Kind U I V Id.
 set (q:=slot (fst(s t)) l).
 assert (M:StqFastTypeQIdentity.stored (fst(s t)) q=Z.of_nat n).
 { rewrite (NpcDeepStaTlbPeek.tag _ _ _ _ _ (MatchPath.earlier _ _ _ _ t J ltac:(lia)) I) in Id.
   destruct l as [|[|[|l]]];[exact Id|exact Id|exact Id|lia]. }
 pose proof (MatchPath.earlier _ _ _ _ t J ltac:(lia)) as D.
 destruct (Frame.at_edge _ _ _ _ D) as [d H].
 assert (Q:0<=q<64).
 { assert (P:StqFastTypeQBTarget.valid_p (port l)).
   { destruct StqFastTypeQBTarget.pins as [P [R T]].
     destruct l as [|[|[|l]]];[exact P|exact R|exact T|lia]. }
   exact (proj1 (StqWrite.full _ _ H _ 6 ltac:(lia) (proj1 P))). }
 pose proof (contains _ _ _ _ H Q I V eq_refl) as C0.
 destruct (proj1 (decoder _ _ (port l) _ H Q ltac:(destruct l as [|[|[|l]]];[now left|now right;left|now right;right|lia])) C0) as [W _].
 assert (X:NpcDeepStaTlbOrigin.detail env s t (slot (fst(s t)) l)
             (StqStaRequest.request_at env s t (NpcDeepStaTlbLane.path_at l))).
 { destruct l as [|[|[|l]]].
   - exact (NpcDeepStaTlbOrigin.chosen_detail _ _ _ _ D StqFastTypeQBPort.t0 (or_introl eq_refl) W).
   - exact (NpcDeepStaTlbOrigin.chosen_detail _ _ _ _ D StqFastTypeQBPort.t1 (or_intror (or_introl eq_refl)) W).
   - exact (NpcDeepStaTlbOrigin.chosen_detail _ _ _ _ D StqFastTypeQBPort.t2 (or_intror (or_intror eq_refl)) W).
   - lia. }
 fold q in X. destruct X as [[_ [F [[Live Pf] _]]]|(z&A&S&G&_)].
 - pose proof (proj1 (proj1 (proj2 C) t ltac:(lia))) as R.
   pose proof (NpcDeepStaTlbOpen.opened _ _ _ t q D ltac:(intros u k T;apply N;lia)
     ltac:(lia) R Q Live Pf F) as K.

   destruct (NpcDeepTagUnited.shared _ _ _ _ J N (FrontRetired.pending _ _ _ _ J N)) as (D0&C1&_).
   destruct (StqFastTypeQRProof.maintained _ _ _ _ J D0 N C1) as [_ Windows].
   destruct (Windows t ltac:(lia) R q Q K) as (x&_&Req&Addr&_).
   unfold StqFastTypeQRing.store,StqFastTypeQRing.idx in Req. rewrite <-Addr,M,Nat2Z.id in Req.
   exact (NpcDeepLoadTlbClass.held _ _ _ _ _ _ J C Kind t ltac:(lia) (proj1 (Z.eqb_eq _ _) Req)).
 - destruct (NpcDeepStaTlbRouteVA.hit _ _ _ _ _ _ D A S G) as [P Y].
   destruct t as [|t];[lia|].
   destruct (NpcDeepStaTlbDirect.origin _ _ _ _ _ _ t _ _ J N B ltac:(lia) Q P Y M)
    as (_&u&k&[r [_ [_ [_ [Range Ship]]]]]&Age&Tgt&_).
   destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ (Datatypes.S u) J ltac:(lia))) as [f H0].
   assert (Eq:Datatypes.S u=a).
   { destruct (Nat.eq_dec (Datatypes.S u) a);[assumption|].
     pose proof (proj1 (proj2 (proj2 (proj1 (proj2 C) a ltac:(lia))))) as Bound.
     pose proof (proj2 (proj2 C) (Datatypes.S u) ltac:(lia)) as Clear.
     rewrite (proj1 (WbRobEnqueue.selected _ _ _ _ H0 Bound Tgt)) in Clear. discriminate. }
   subst a. destruct Kind as [m [Wt Case]]. rewrite (WbRobEnqueue.same _ _ n k m H0 Tgt Wt) in Ship,Range.
   destruct (StqFastTypeQIssue.issue _ _ _ _ H0 Range Ship) as (Active&Req&Ty&_).
   pose proof (N (Datatypes.S u) m ltac:(lia) Active Req) as Ex. lia.
Qed.
End NpcDeepLoadTlbCross.
