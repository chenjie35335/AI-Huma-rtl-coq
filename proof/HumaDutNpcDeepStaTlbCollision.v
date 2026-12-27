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

From Huma Require Import HumaDutEdge HumaDutStqStaMode HumaDutStqProtocol HumaDutLoadHistory
 HumaDutGprOrigin HumaDutGprOriginMatch HumaDutSlots HumaDutStqStaStage
 HumaDutPipelineStoreReport HumaDutPipelineSv32Store HumaDutStqFastTypeQBPayload HumaDutStqFastTypeQBPayloadAge
 HumaDutNpcDeepStaTlbMap HumaDutNpcDeepStaTlbStore HumaDutNpcDeepStaTlbRecord
 HumaDutNpcDeepStaTlbWitness HumaDutNpcDeepStaTlbLookup HumaDutNpcDeepStaTlbStable HumaDutNpcDeepStaTlbLane
 HumaDutPriority HumaDutStqFastTypeQNoA HumaDutIrqWinner HumaDutPipelineAddress
 HumaDutPipelineStoreStall HumaDutStqStaWitness HumaDutCsrEvent.
Import NpcDeepStaTlbLane.
From Huma Require Import HumaDutNpcDeepStaTlbRetire HumaDutNpcDeepStaTlbCompete HumaDutNpcDeepStaTlbQuiet
 HumaDutNpcDeepStaTlbPeek HumaDutNpcDeepStaTlbOwner HumaDutNpcDeepStaTlbPins HumaDutStqTrace HumaDutMatchPath.
Module NpcDeepStaTlbCollision.
Import Bus NpcDeepStaTlbMap NpcDeepStaTlbStore StqFastTypeQBPayload StqFastTypeQBPayloadAge
 NpcDeepStaTlbCompete NpcDeepStaTlbOwner.
Local Opaque StqTrace.ff.
Definition different st q r l:=request st l -> slot st l<>q -> StqTrace.ff st (slot st l) 15 7<>r.
Definition isolated (s:nat->IFF) j i k n:=
 let q:=qid s j i in let r:=rob s j i in
 (forall l,(n<l<3)%nat -> different (fst(s k)) q r l) /\
 forall t,(k<t<j)%nat ->
 (forall l,(l<3)%nat -> different (fst(s t)) q r l) /\
 avoids (fst(s t)) r (skipn 3 NpcDeepStaTlbPins.lanes).
Definition translated (s:nat->IFF) j i k n:=
 StqStaMode.direct (fst(s j))=false ->
 leaf (fst(s j)) i (fst(s k)) n \/
 NpcDeepStaTlbRecord.origin s j i k n \/ isolated s j i k n.
Lemma other init env s t q r l:
 DutTrace.legal init env s t -> (l<3)%nat -> different (fst(s t)) q r l ->
 (request (fst(s t)) l -> slot (fst(s t)) l<>q) ->
 request (fst(s t)) l -> pick (fst(s t)) 7 (NpcDeepStaTlbPins.rob (lane_at l))<>r.
Proof.
 intros L I D Q V. rewrite (NpcDeepStaTlbPeek.tag _ _ _ _ _ L I).
 specialize (D V (Q V)). destruct l as [|[|[|l]]];[exact D|exact D|exact D|lia].
Qed.
Lemma early n a: (n<3)%nat -> In a (firstn (2-n) NpcDeepStaTlbPins.lanes) ->
 exists l,(n<l<3)%nat /\ a=lane_at l.
Proof.
 intros N A. destruct n as [|[|[|n]]];[| |contradiction|lia].
 - destruct A as [<-|[<-|[]]];[exists 2%nat|exists 1%nat];split;[lia|reflexivity|lia|reflexivity].
 - destruct A as [<-|[]]. exists 2%nat. split;[lia|reflexivity].
Qed.
Theorem cleared init env s j i a b m p k n:
 DutTrace.legal init env s j -> span env s j i a b -> last (sta env s j i) a j m p ->
 (S m<=k<j)%nat -> selected env s j i k n ->
 isolated s j i k n -> NpcDeepStaTlbWitness.isolated s j i k n.
Proof.
 intros L B M R Y [E T]. split.
 - intros v A. destruct (early _ _ (proj1 Y) A) as [l [I ->]].
   pose proof (MatchPath.earlier _ _ _ _ k L ltac:(lia)) as D. destruct (Frame.at_edge _ _ _ _ D) as [d H].
   exact (other _ _ _ _ _ _ _ D (proj2 I) (E l I)
     (higher _ _ _ _ _ H (proj1 (held _ _ _ _ _ _ _ L B)) I (proj1 (proj2 Y)))).
 - intros t U v A. destruct (T t U) as [D Z].
   assert (G:forall l,(l<3)%nat -> request (fst(s t)) l ->
             pick (fst(s t)) 7 (NpcDeepStaTlbPins.rob (lane_at l))<>rob s j i).
   { intros l I. exact (other _ _ _ _ _ _ _ (MatchPath.earlier _ _ _ _ t L ltac:(lia)) I (D l I)
       (NpcDeepStaTlbQuiet.none _ _ _ _ _ _ _ _ _ _ _ L B M R Y t l U I)). }
   destruct A as [<-|[<-|[<-|A]]];[exact (G 2%nat ltac:(lia))|exact (G 1%nat ltac:(lia))|
      exact (G 0%nat ltac:(lia))|exact (Z v A)].
Qed.
Theorem reduce init env s j i a b m p k n:
 DutTrace.legal init env s j -> span env s j i a b -> last (sta env s j i) a j m p ->
 (S m<=k<j)%nat -> selected env s j i k n ->
 translated s j i k n -> NpcDeepStaTlbRetire.translated s j i k n.
Proof.
 intros L B M R Y D F. destruct (D F) as [X|[X|X]];[left;exact X|right;left;exact X|].
 right;right. exact (cleared _ _ _ _ _ _ _ _ _ _ _ L B M R Y X).
Qed.
End NpcDeepStaTlbCollision.
