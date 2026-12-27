From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import Frame.

From Huma Require Import HumaDutStqDataMerge.
Import StqDataMerge.

From Huma Require Import HumaDutStqFastTypeQBFwdRoute HumaDutStateNextProducer.

From Huma Require Import HumaDutStqFastTypeQBHeldGrant HumaDutStqFastGate HumaDutWbRobCommit.

From Huma Require Import HumaDutStqFastTypeQBHeldTime HumaDutStqFastTypeQBHeldLocked
 HumaDutStqFastTypeQBHeldWideTime.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutWbRobRetained HumaDutEdge
 HumaDutStateNextLocal HumaDutCsrPathIqAfterDisjoint HumaDutCsrPathIqLoadMatch
 HumaDutPipelineRegisterReference HumaDutCsrPathIqOperandMap HumaDutAddMove HumaDutStqDataVersion
 HumaDutStqDataArch HumaDutStqDataFold.
From Huma Require Import HumaDutNpcDeepLdIqAgLock HumaDutNpcDeepLdIqAgPressure.
Module PipelineHeldAge.
Import StqFastTypeQBFwdRoute StqFastGate StqFastTypeQBHeldTime StqFastTypeQBHeldWideTime
 WbRobRetained PipelineRegisterReference.
Lemma old st k i r : fst (StqDataVersion.version st k i r)<>k ->
 snd (StqDataVersion.version st k i r)=StqDataArch.tag_at st r.
Proof.
 induction i as [|i IH];[reflexivity|].
 cbn [StqDataVersion.version]. destruct (StqDataFold.hit _ _ _);[intros X;contradict X;reflexivity|exact IH].
Qed.
Lemma source st k i x b :
 let v:=version st k i x b in let r:=CsrPathIqOperandMap.src x b in
 fst v<>k -> 0<r<32 /\ snd v=StqDataArch.tag_at st r.
Proof.
 intros v r.
 assert (B:0<=r<32) by (destruct b;[exact (bitSlice_bounds 20 25 x)|exact (bitSlice_bounds 15 20 x)]).
 assert (H:v=(if r=?0 then (k,0) else StqDataVersion.version st k i r)) by (destruct b;reflexivity).
 rewrite H. destruct (r=?0) eqn:E;[intros X;contradict X;reflexivity|].
 apply Z.eqb_neq in E. intro K. split;[lia|now apply old].
Qed.
Lemma excludes init env s j n i x b :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) ->
 DutTrace.signal (env j) reset_n_id 1 1 -> DutTrace.signal (env (S j)) reset_n_id 1 1 ->
 (0<j)%nat -> StateNextLocal.reserved (fst(s j)) n ->
 let v:=version (fst(s(S j))) (S j) i x b in
 fst v<>S j -> snd v<>recorded_tag (fst(s j)) n.
Proof.
 intros L N R P J A v F.
 destruct (source _ _ _ _ _ F) as [Y X]. unfold v. rewrite X.
 exact (CsrPathIqAfterDisjoint.absent _ _ _ _ _ _ L R P N J A Y).
Qed.
Lemma retry_after init env s k q i x b j :
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k ->
 DutTrace.signal (env k) reset_n_id 1 1 -> ready env s q k -> (S q<k)%nat ->
 let v:=version (fst(s k)) k i x b in
 (q<fst v<=k)%nat -> 0<snd v<128 -> (j<27)%nat ->
 StqDataMerge.hit (fst(s q)) (snd v) (feed j)=true -> ~priority (fst(s q)) j ->
 StqFastTypeQBHeldLocked.carried (fst(s(S q))) j ->
 (S q<fst v)%nat.
Proof.
 intros L N R P Age v Time V J H U C.
 destruct (Nat.eq_dec (S q) (fst v)) as [T|T];[|lia].
 destruct (Nat.eq_dec (fst v) k) as [K|K].
 { lia. }
 assert (Bound:(Nat.pred k<=fst v)%nat).
 { pose (r:=CsrPathIqOperandMap.src x b).
   assert (B:v=(if r=?0 then (k,0) else StqDataVersion.version (fst(s k)) k i r)) by (destruct b;reflexivity).
   rewrite B. destruct (r=?0);[cbn;lia|pose proof (AddMove.bounded (fst(s k)) k i r);lia]. }
 assert (Z:k=S(S q)) by lia. subst k.
 destruct (retry _ _ _ _ _ _ L P H U C) as [Pr [Hit _]].
 destruct (P (S q) ltac:(lia)) as [Y Clear].
 pose proof (DutEdge.previous _ _ _ _ L) as Lq.
 destruct (Frame.at_edge _ _ _ _ Lq) as [d D].
 pose proof (StqFastTypeQBHeldGrant.arrive _ _ _ _ D
   (WbRobCommit.running _ _ _ _ Lq Y) Clear J Pr Hit) as Grant.
 destruct (occupied _ _ _ _ D Grant Hit) as (n&z&A).
 destruct (CsrPathIqLoadMatch.issue _ _ _ _ (S q) L N ltac:(lia) _ _ _ A ltac:(lia)) as (Win&Pending&Tag).
 assert (Res:StateNextLocal.reserved (fst(s(S q))) n).
 { split;[exact (conj (StateNextProducer.bound _ _ _ _ A) (conj Win Pending))|rewrite Tag;lia]. }
 contradiction (excludes _ _ _ _ _ i x b L N Y R ltac:(lia) Res K (eq_sym Tag)).
Qed.
Definition held (s:nat->IFF) q a :=
 forall j,(4<=j<27)%nat -> StqDataMerge.hit (fst(s q)) a (feed j)=true ->
 ~priority (fst(s q)) j -> StqFastTypeQBHeldLocked.carried (fst(s(S q))) j.
Lemma locked init env s k q i x b :
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k ->
 DutTrace.signal (env k) reset_n_id 1 1 -> ready env s q k -> (S q<k)%nat ->
 let v:=version (fst(s k)) k i x b in (q<fst v<=k)%nat -> 0<snd v<128 ->
 (0<q)%nat -> NpcDeepLdIqAgLock.hold s q (snd v) -> NpcDeepLdIqAgPressure.locked s q (snd v) (fst v).
Proof.
 intros L N R P B v T V Q W j J H U. pose proof (NpcDeepLdIqAgLock.full init env s k q (snd v) L N ltac:(lia) W j J H U) as C.
 split;[exact (retry_after init env s k q i x b j L N R P B T V (proj2 J) H U C)|exact C].
Qed.
End PipelineHeldAge.
