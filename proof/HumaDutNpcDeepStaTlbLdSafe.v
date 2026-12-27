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
From Huma Require Import HumaDutNpcDeepStaTlbLdClash HumaDutNpcDeepStaTlbLdLive
 HumaDutNpcDeepStaTlbLdGate HumaDutNpcDeepStaTlbLdArray HumaDutStqFastTypeQPlain
 HumaDutNpc HumaDutNpcDeepLdState HumaDutNpcDeepLdKeep HumaDutNpcDeepStaTlbCollision.
Module NpcDeepStaTlbLdSafe.
Import Bus NpcDeepStaTlbMap NpcDeepStaTlbStore StqFastTypeQBPayload StqFastTypeQBPayloadAge
 NpcDeepStaTlbOwner NpcDeepStaTlbCollision.
Lemma excluded init env s j i a b t:
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j -> Npc.ty (fst(s j)) i=6 ->
 span env s j i a b -> (a<t<j)%nat ->
 avoids (fst(s t)) (rob s j i) (skipn 3 NpcDeepStaTlbPins.lanes).
Proof.
 intros L N Y B T v A.
 assert (G:forall l,(14<=l<18)%nat -> NpcDeepStaTlbLdGate.sent (fst(s t)) l ->
   pick (fst(s t)) 7 (NpcDeepStaTlbPins.rob (NpcDeepStaTlbLdArray.lane l))<>rob s j i).
 { intros l I V W.
   destruct (NpcDeepStaTlbLdLive.active init env s t l (MatchPath.earlier _ _ _ _ (S t) L ltac:(lia))
     ltac:(intros u h X;apply N;lia) ltac:(lia) I V) as (Q&D&X).
   rewrite D in W.
   assert (S:NpcDeepLdState.busy (fst(s t)) (NpcDeepStaTlbLdArray.row (fst(s t)) l)=true).
   { unfold NpcDeepLdState.busy. apply negb_true_iff. apply Z.eqb_neq.
     unfold NpcDeepLdKeep.state in X. lia. }
   destruct (NpcDeepStaTlbLdClash.same _ _ _ _ _ _ _ _ _ L N B T Q S W) as [U|U];lia. }
 destruct A as [<-|[<-|[<-|[<-|[]]]]];[exact (G 17%nat ltac:(lia))|exact (G 16%nat ltac:(lia))|
 exact (G 15%nat ltac:(lia))|exact (G 14%nat ltac:(lia))].
Qed.
Definition separate (s:nat->IFF) j i k n:=
 let q:=qid s j i in let r:=rob s j i in
 (forall l,(n<l<3)%nat -> different (fst(s k)) q r l) /\
 forall t,(k<t<j)%nat -> forall l,(l<3)%nat -> different (fst(s t)) q r l.
Definition translated (s:nat->IFF) j i k n:=
 StqStaMode.direct (fst(s j))=false ->
 leaf (fst(s j)) i (fst(s k)) n \/
 NpcDeepStaTlbRecord.origin s j i k n \/ separate s j i k n.
Theorem reduce init env s j i a b m p k n:
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j -> Npc.ty (fst(s j)) i=6 ->
 span env s j i a b -> last (sta env s j i) a j m p ->
 (S m<=k<j)%nat -> selected env s j i k n ->
 translated s j i k n -> NpcDeepStaTlbRetire.translated s j i k n.
Proof.
 intros L N Y B M R U X. apply (NpcDeepStaTlbCollision.reduce _ _ _ _ _ _ _ _ _ _ _ L B M R U).
 intro F. destruct (X F) as [D|[D|[A G]]];[left;exact D|right;left;exact D|].
 right;right. split;[exact A|]. intros t T. split;[exact (G t T)|].
 exact (excluded _ _ _ _ _ _ _ t L N Y B ltac:(pose proof (proj1 M);lia)).
Qed.
End NpcDeepStaTlbLdSafe.
