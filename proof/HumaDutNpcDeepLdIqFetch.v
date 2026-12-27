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

From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutStqDataPath.
Import StqDataPath.
From Huma Require Import HumaDutStqDataForward HumaDutStqDataMerge HumaDutStqDataProducer
 HumaDutArbReplay.
Import StqDataMerge StqDataForward.

From Huma Require Import HumaDutArbResults HumaDutWbRobExclusive HumaDutStqDataTag
 HumaDutStqDataMatchTag HumaDutStqDataVersion.

From Huma Require Import HumaDutStqFastLate HumaDutStqFastHistory.

From Huma Require Import HumaDutStqFastTypeQBFwdTime HumaDutStqFastTypeQBHeldTime.
From Huma Require Import HumaDutStqFastTypeQBHeldWideTime.
From Huma Require Import HumaDutWbRobNonzero HumaDutWbRobCommit HumaDutPriority HumaDutRobDonePhysical HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBHeldSeedOnce HumaDutNpcDeepLdIqVersion HumaDutNpcDeepLdIqNetworks.
Module NpcDeepLdIqFetch.
Import StqDataVersion StqFastHistory StqFastTypeQBHeldTime NpcDeepLdIqVersion.
Lemma agree st a x cs :
 (forall c,In c cs -> StqDataMerge.hit st a c=true -> StqDataMerge.read st 32 (StqDataPath.x c)=x) ->
 merged st a cs=(if existsb (StqDataMerge.hit st a) cs then x else 0).
Proof.
 induction cs as [|c cs IH];intro M;[reflexivity|].
 change (Z.lor (StqDataMerge.term st a c) (merged st a cs) = if StqDataMerge.hit st a c || existsb (StqDataMerge.hit st a) cs then x else 0). unfold StqDataMerge.term at 1. rewrite IH by (intros;apply M;auto with datatypes).
 destruct (StqDataMerge.hit st a c) eqn:E.
 - rewrite (M c (or_introl eq_refl) E). cbn [orb]. destruct (existsb _ _);[apply Z.lor_diag|apply Z.lor_0_r].
 - apply Z.lor_0_l.
Qed.
Lemma effective init env s k a h :
 DutTrace.legal init env s (S h) -> (0<k<h)%nat -> 0<a<128 ->
 active s k h -> ready env s k h -> once s k a h ->
 StqFastTypeQBHeldWideTime.pressure s k a h ->
 NpcDeepLdIqNetworks.read (fst(s k)) a=ArbReplay.replay s a h.
Proof.
 intros L T N A R O W.
 pose proof (DutEdge.previous _ _ _ _ L) as H.
 pose proof (StqDataTag.prefix _ _ _ _ (S k) H ltac:(lia)) as P.
 pose proof (DutEdge.previous _ _ _ _ P) as J.
 pose proof (proj1 (R k ltac:(lia))) as Y.
 unfold NpcDeepLdIqNetworks.read.
 rewrite <- StqDataProducer.forward_value,<- (StqDataProducer.edge _ _ _ _ a P Y ltac:(lia)),(StqDataProducer.history _ _ _ _ _ P N).
 unfold StqDataProducer.from_sources.
 destruct (fast (fst(s k)) a) eqn:F.
 - assert (Q:late (fst(s k)) a=false).
   { destruct k as [|k];[lia|]. apply (proj2 (StqFastLate.driven _ _ _ _ a J ltac:(lia) (WbRobCommit.running _ _ _ _ J Y))).
     destruct (ArbResults.results _ _) as [|y ys] eqn:E;[reflexivity|].
     assert (V:In y (ArbResults.results (fst(s k)) a)) by (rewrite E;now left).
     destruct (WbRobExclusive.from_lane _ _ _ _ _ V) as (l&r&M&B&_).
     exfalso. exact (proj2 O F k eq_refl (StqFastTypeQBFwdTime.origin _ _ _ _ a l r
       (DutEdge.previous _ _ _ _ J) ltac:(lia) M B)). }
   rewrite Q,Z.lor_0_l.
   rewrite (agree _ _ (ArbReplay.replay s a h) _ (fun c => StqFastTypeQBHeldWideTime.replay _ _ _ _ a _ c H ltac:(lia) R A (proj2 T) O W)).
   unfold fast in F. now rewrite F.
 - assert (NZ:a<>0) by lia.
   pose proof (StqDataMatchTag.replay _ _ _ k a (h,a) J H
    (conj eq_refl (conj NZ (StqFastTypeQBFwdTime.stable _ _ _ _ a _ H (proj2 T) ltac:(lia) A (miss _ _ _ _ O F) F)))) as Z.
   unfold fetch in Z. cbn [fst snd] in Z. now rewrite (proj2 (Z.eqb_neq a 0) ltac:(lia)) in Z.
Qed.
Theorem read init env s j i t m k r :
 DutTrace.legal init env s (S j) -> Priority.event (env j) (env(S j)) (fst(s j)) i ->
 (i<8)%nat -> StqFastTypeQPlain.no_atomic s (S j) ->
 WbRobNonzero.allocated_lane s j (RobPhysical.index (fst(s j)) i) t m ->
 0<r<32 -> (S t<k)%nat ->
 let v:=version (fst(s j)) j i r in
 (k<fst v)%nat -> 0<snd v<128 ->
 StqFastTypeQBHeldWideTime.pressure s k (snd v) (fst v) ->
 StqFastTypeQBHeldSeedOnce.pending s k (snd v) ->
 NpcDeepLdIqNetworks.read (fst(s k)) (snd v)=fetch s v.
Proof.
 intros L E I N D R K v P V W X.
 pose proof (bounded (fst(s j)) j i r) as J. fold v in J.
 pose proof (once_at init env s j i t m L E I N D k r R K P ltac:(fold v;lia) W X) as O.
 destruct (timing init env s j i t m L E I N D k (fst v) ltac:(lia)) as [Y A].
 unfold fetch. rewrite (proj2 (Z.eqb_neq (snd v) 0) ltac:(lia)).
 exact (effective init env s k (snd v) (fst v) (StqDataTag.prefix _ _ _ _ (S (fst v)) L ltac:(lia)) ltac:(lia) V A Y O W).
Qed.
End NpcDeepLdIqFetch.
