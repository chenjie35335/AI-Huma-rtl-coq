From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

Import Bus.

From Huma Require Import HumaDutStqWrite HumaDutRobDoneEnqueue.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutNpcDeepLdState.

From Huma Require Import HumaDutNpcDeepLdIqFreeMask HumaDutNpcDeepLdIqPicker HumaDutNpcDeepLdIqIndex
 HumaDutNpcDeepLdIqFree HumaDutNpcDeepLdIqForward HumaDutNpcDeepLdIqOrigin HumaDutNpcDeepLdIqSources
 HumaDutLdOwnerUpdate HumaDutLdOwnerClass HumaDutLdOwnerRank HumaDutNpcDeepLdIqRequest
 HumaDutStqWrite HumaDutRobDoneTally HumaDutRobDoneEnqueue HumaDutReadRoute.

From Huma Require Import HumaDutPipelineWriteFirst.
Module PipelineWriteRank.
Import StqWrite NpcDeepLdIqOrigin LdOwnerRank.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma both i:(i<8)%nat -> req st i=true -> RobTally.offer st i=true.
Proof.
 intro I. pose proof (RobTally.offered _ _ H _ I) as C.
 pose proof (flagbit d st H _ (proj1 (proj2 (NpcDeepLdIqRequest.ports _ I)))) as G.
 pose proof (LdOwnerClass.both _ _ H _ _ _ _ _ (NpcDeepLdIqSources.incoming _ I) C G) as E.
 unfold req,flag_of. rewrite (ReadRoute.bit_value _ _ _ _ E). intros X.
 exact (proj1 (andb_prop _ _ X)).
Qed.
Lemma previous m j: fired st m -> (j<Z.to_nat (rank st m))%nat ->
 exists a,(a<m)%nat /\ fired st a /\ Z.to_nat (rank st a)=j.
Proof.
 intros F J. pose proof (proj1 F) as E. pose proof (proj1 E) as M.
 unfold rank in *. destruct (RobEnqueue.onto (req st) m (Z.of_nat j) ltac:(lia)) as (a&A&B&T).
 exists a. split;[assumption|]. split;[|lia]. split.
 - split;[lia|]. rewrite (RobEnqueue.prefix _ _ H _ E _ A). exact (both a ltac:(lia) B).
 - exact (NpcDeepLdIqSources.issued _ _ H a ltac:(lia) B).
Qed.
Hypothesis U:routed d st.
Lemma source m:fired st m -> let q:=addr st m in
 0<=q<64 /\ NpcDeepLdIqFreeMask.chosen (Z.to_nat (rank st m)) st q=true.
Proof.
 intro F. destruct (NpcDeepLdIqFree.valid _ _ H _ F) as [I G].
 destruct (NpcDeepLdIqPicker.winner _ _ H _ I G) as (Q&_&X).
 cbv zeta. rewrite (NpcDeepLdIqIndex.address _ _ H _ U F). exact (conj Q X).
Qed.
Lemma lower m r:fired st m -> 0<=r<addr st m -> NpcDeepLdState.busy st r=false ->
 exists a,(a<m)%nat /\ fired st a /\ addr st a=r.
Proof.
 intros F R B. destruct (source _ F) as [Q C].
 pose proof (proj1 (NpcDeepLdIqFree.valid _ _ H _ F)) as I.
 pose proof (PipelineWriteFirst.minimum _ _ H _ _ _ I R (proj2 Q) C) as M.
 destruct (PipelineWriteFirst.prior _ _ H _ r I ltac:(lia) B M) as (j&J&Y).
 destruct (previous _ _ F J) as (a&A&D&T).
 destruct (source _ D) as [V X]. rewrite T in X.
 exists a. refine (conj A (conj D _)).
 exact (PipelineWriteFirst.single _ _ H j (addr st a) r ltac:(lia) V ltac:(lia) X Y).
Qed.
Theorem full q r:0<=q<64 -> LdOwnerUpdate.allocated st q=true -> 0<=r<q ->
 NpcDeepLdState.busy st r=true \/ LdOwnerUpdate.allocated st r=true.
Proof.
 intros Q A R. destruct (NpcDeepLdState.busy st r) eqn:B;[left;reflexivity|right].
 destruct (NpcDeepLdIqSources.allocated _ _ H _ Q A) as (m&F&E&_). subst q.
 destruct (lower _ _ F R B) as (a&_&D&Y). rewrite <- Y.
 exact (NpcDeepLdIqForward.push _ _ H _ D ltac:(lia)).
Qed.
End Run.
End PipelineWriteRank.
