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

From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutNpcDeepLdIqSelector HumaDutNpcDeepLdIqIndex HumaDutNpcDeepLdIqOrigin
 HumaDutNpcDeepLdIqSources HumaDutLdOwnerUpdate HumaDutLdOwnerClass HumaDutLdOwnerRank
 HumaDutNpcDeepLdIqRequest HumaDutStqWrite HumaDutRobDoneTally HumaDutReadRoute.

From Huma Require Import HumaDutPipelineWriteWidth HumaDutNpcDeepLdIqCount.
Module PipelineWriteSix.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma same i:(i<7)%nat -> LdOwnerRank.req st i=NpcDeepLdIqRank.req st i.
Proof.
 intro I. pose proof (RobTally.offered _ _ H _ ltac:(exact (Nat.lt_trans i 7 8 I ltac:(lia)))) as C.
 destruct (NpcDeepLdIqRequest.ports i ltac:(lia)) as (_&P&_&V).
 pose proof (StqWrite.flagbit d st H _ P) as G.
 pose proof (LdOwnerClass.both _ _ H _ _ _ _ _ (NpcDeepLdIqSources.incoming i ltac:(lia)) C G) as E.
 pose proof (LdOwnerClass.both _ _ H _ _ _ _ _ (V I) C G) as X.
 unfold NpcDeepLdIqRank.req,LdOwnerRank.req,StqWrite.flag_of.
 rewrite (ReadRoute.bit_value _ _ _ _ E),(ReadRoute.bit_value _ _ _ _ X). reflexivity.
Qed.
Lemma rank i:(i<8)%nat -> LdOwnerRank.rank st i=NpcDeepLdIqRank.rank st i.
Proof.
 unfold NpcDeepLdIqRank.rank,LdOwnerRank.rank. induction i as [|i IH];intro I;[reflexivity|].
 cbn [RobTally.tally]. rewrite (IH ltac:(lia)),(same i ltac:(lia)). reflexivity.
Qed.
Theorem bound i:NpcDeepLdIqOrigin.fired st i -> (Z.to_nat (LdOwnerRank.rank st i)<6)%nat.
Proof.
 intros [A B]. rewrite (rank _ (proj1 A)). exact (PipelineWriteWidth.fits _ _ H _ A B).
Qed.
Theorem assigned q:routed d st -> 0<=q<64 -> LdOwnerUpdate.allocated st q=true ->
 In q (map (NpcDeepLdIqSelector.port_id st) (seq 0 6)).
Proof.
 intros U Q A. destruct (NpcDeepLdIqSources.allocated _ _ H _ Q A) as (m&M&E&_).
 rewrite (NpcDeepLdIqIndex.address _ _ H _ U M) in E.
 apply in_map_iff. exists (Z.to_nat (LdOwnerRank.rank st m)). split;[exact E|apply in_seq;pose proof (bound _ M);lia].
Qed.
End Run.
End PipelineWriteSix.
