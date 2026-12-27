From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.

From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

Local Open Scope Z_scope.

Local Open Scope Z_scope.

From Huma Require Import HumaDutStqDataVersion HumaDutArbReplay.

Local Open Scope Z_scope.
From Huma Require Import HumaDutStqDataProducer.

Local Open Scope Z_scope.
From Huma Require Import HumaDutStqDataTag HumaDutStqDataForward HumaDutStqDataMerge
 HumaDutStqDataLive HumaDutStqDataWitness HumaDutStqDataMatchTag HumaDutStqDataResolve.

Local Open Scope Z_scope.

From Huma Require Import HumaDutArbProducer HumaDutArbHistory HumaDutStqFastHistory
 HumaDutStqFastUnique.
From Huma Require Import HumaDutCsrPathHandoff HumaDutCsrPathMarkerOrigin HumaDutNpcDeepLdIqNetworks.
Module NpcDeepLdIqInterval.
Import StqDataForward.
Definition safe (s:nat->IFF) j k a :=
 let st:=fst(s j) in
 if fast st a then
   StqFastUnique.reserved s j a /\
   (forall c, In c live_producers -> StqDataMerge.hit st a c=true ->
      StqFastHistory.winner s j k a c)
 else forall q,(j<=q<k)%nat -> ArbProducer.quiet (fst(s q)) a.
Lemma replay init env s j k a :
 DutTrace.legal init env s (S k) -> (0<j<k)%nat ->
 (forall q,(j<=q<=k)%nat -> flag (fst(s q)) PhysicalGuard.running=true) ->
 0<a<128 -> safe s j k a ->
 NpcDeepLdIqNetworks.read (fst(s j)) a mod 2^32=ArbReplay.replay s a k mod 2^32.
Proof.
 intros L B R N W.
 pose proof (StqDataTag.prefix _ _ _ _ (S j) L ltac:(lia)) as J.
 pose proof (DutEdge.previous _ _ _ _ J) as P.
 pose proof (DutEdge.previous _ _ _ _ L) as T.
 pose proof (StqDataResolve.reset _ _ _ _ P (CsrPathMarkerOrigin.powered _ _ _ _ P (R j ltac:(lia)))) as Y.
 unfold NpcDeepLdIqNetworks.read.
 rewrite <- StqDataProducer.forward_value,<- (StqDataProducer.edge _ _ _ _ a J Y ltac:(lia)),(StqDataProducer.history _ _ _ _ _ J N).
 unfold safe in W. destruct (fast (fst(s j)) a) eqn:F.
 - destruct W as [U G].
   pose proof (CsrPathHandoff.separate init env s j k a P (proj1 B) ltac:(lia) (R j ltac:(lia)) F U G) as Z0.
   apply (StqDataWitness.combine s j a 32 _ ltac:(lia)).
   split.
   + intros [X|X];[change (fast (fst(s j)) a=false) in X|];congruence.
   + apply Forall_forall. intros c I H.
     rewrite (StqFastHistory.value init env s j k a c T ltac:(lia)
       (fun q Q=>R q ltac:(lia)) (G c I H) H). reflexivity.
 - unfold StqDataProducer.from_sources. rewrite F.
   assert (D: StqDataMatchTag.same_tag s j a (k,a)).
   { split;[reflexivity|]. split;[lia|]. cbn [fst].
     intros n Q. rewrite Nat.min_l,Nat.max_r in Q by lia.
     destruct n as [|q];[lia|]. cbn [ArbHistory.event]. rewrite R by lia.
     apply ArbProducer.silent. apply W;lia. }
   pose proof (StqDataMatchTag.replay _ _ _ _ a (k,a) P T D) as K.
   unfold StqDataVersion.fetch in K. cbn [fst snd] in K. now rewrite (proj2 (Z.eqb_neq a 0) ltac:(lia)) in K;rewrite K.
Qed.
End NpcDeepLdIqInterval.
