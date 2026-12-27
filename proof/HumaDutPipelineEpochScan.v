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
From Huma Require Import HumaDutEdge.

Import Bus.

From Huma Require Import HumaDutNpcDeepLdIqLsuPairs.

From Huma Require Import HumaDutNpcDeepLdIqLsuBack HumaDutNpcDeepLdIqLsuConsistent
 HumaDutNpcDeepLdIqLsuPriority HumaDutNpcDeepLdIqLsuClean HumaDutPipelineWriteConflict
 HumaDutStqFastTypeQPlain HumaDutWbRobRetained HumaDutStateNextProducer HumaDutCsrPathIqLoadResult
 HumaDutWbRobRetained.
From Huma Require Import HumaDutPipelineL1Rank HumaDutPipelineL1Slots HumaDutPipelineL1Unique
 HumaDutPipelineWriteEvidence HumaDutPipelineWriteWinner HumaDutNpcDeepLdIqLsuTlCheck
 HumaDutNpcDeepLdAg HumaDutLdOwnerRead HumaDutNpcDeepLdKeep.
From Huma Require Import HumaDutPipelineLoadUnique HumaDutPipelineLoadPending
 HumaDutPipelineWriteConflict HumaDutNpcDeepLdIqLsuConsistent.
From Huma Require Import HumaDutPipelineLoadEqual HumaDutExLoadQueue.
From Huma Require Import HumaDutPipelineLoadConsensus HumaDutPipelineStoreResidency
 HumaDutPipelineWriteResource HumaDutPipelineStoreRound HumaDutPipelineStoreWinner
 HumaDutPipelineWriteClass HumaDutPipelineWriteCurrent HumaDutPipelineEpochIssued
 HumaDutPipelineEpochMixed.
From Huma Require Import HumaDutPipelineLoadHazard HumaDutPipelineEpochCost
 HumaDutPipelineEpochBank HumaDutPipelineEpochBoot HumaDutPipelineRetryEntry
 HumaDutPipelineRetryCause HumaDutPipelineRetryLower HumaDutPipelineRetryBank
 HumaDutNpcDeepLdIqS2Bank HumaDutLoadCore HumaDutPipelineEpochPressure
 HumaDutPipelineWriteQuota HumaDutPipelineRetryPins HumaDutReadZero.
From Huma Require Import HumaDutPipelineWriteHistory HumaDutPipelineWriteStampSource.
From Huma Require Import HumaDutPipelineEpochService HumaDutPipelineWriteStampTrail
 HumaDutPipelineWriteStamp HumaDutPipelineWriteCache HumaDutPipelineWriteValid
 HumaDutPipelineWriteReq HumaDutNpcDeepLdIqS2Address HumaDutPipelineWriteStampPair.
Module PipelineEpochScan.
Import PipelineEpochService ReadZero LoadLogic NpcDeepLdIqS2Address.
Definition tag w q e:=(bitSlice w 31 32 =? 0) && (bitSlice w 0 6 =? q) && (bitSlice w 6 10 =? e).
Definition stored st i q a e:=
 (PipelineWriteValid.waiting st i && (pending st i =? a) &&
  tag (word st (id (PipelineWriteReq.saved i))) q e) ||
 (PipelineWriteValid.rewind st i && PipelineRetryEntry.issue st i &&
  PipelineWriteValid.busy st i && (queued st i =? a) &&
  tag (word st (id (PipelineWriteCache.slot i))) q e).
Lemma sample st i q a e:PipelineWriteStampTrail.old st i q a e -> stored st i q a e=true.
Proof.
 intros [[[W [M Q]] [A E]]|[[R I] [[B [M Q]] [A E]]]];unfold stored,tag;apply orb_true_iff.
 - left. rewrite !andb_true_iff,!Z.eqb_eq. exact (conj (conj W A) (conj (conj M Q) E)).
 - right. rewrite !andb_true_iff,!Z.eqb_eq.
   exact (conj (conj (conj (conj R I) B) A) (conj (conj M Q) E)).
Qed.
Definition path (s:nat->IFF) q j i k:=
 let a:=physical (fst(s k)) i in let e:=word (fst(s k)) (LdOwnerRead.ff q 3) in
 (request (fst(s j)) i =? a) && (e =? word (fst(s(S j))) (LdOwnerRead.ff q 3)) &&
 forallb (fun t=>stored (fst(s t)) i q a e) (seq k (S j-k)).
Lemma follows env s q j i k:
 PipelineWriteStampSource.source env s q j i k -> PipelineWriteStampSource.tracked s q j i k ->
 path s q j i k=true.
Proof.
 intros (_&_&_&A&E) [_ W]. unfold path;cbv zeta.
 rewrite !andb_true_iff,!Z.eqb_eq. split;[auto|].
 apply forallb_forall. intros t H. apply in_seq in H. apply sample,W. lia.
Qed.
Definition pair s q j i k l r:=
 negb (Nat.eqb i l) && negb (PipelineEpochBank.bank s i k =? PipelineEpochBank.bank s l r) &&
 path s q j i k && path s q j l r &&
 ((Nat.leb 48 k && Nat.leb (k+40) r && run s i k 40) ||
  (Nat.leb 8 k && Nat.leb (k+43) r && run s i k 43)).
Definition scan s q j:=
 existsb (fun i=>existsb (fun k=>existsb (fun l=>existsb (fun r=>
   pair s q j i k l r) (seq (k+40) (S(S j)-(k+40)))) (seq 14 4))
   (seq 8 (S(S j)-48))) (seq 14 4).
Lemma found init env s j q:
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> 0<=q<64 ->
 PipelineLoadHazard.wraps env s j q -> scan s q j=true.
Proof.
 intros L N Q (_&_&_&(k&r&i&l&O&Tr&Tl&_&X&_&_&(m&M&_&G&_)&B&_)&_).
 destruct O as ([I [J [U [K R]]]]&_&_&D&F&A&_).
 pose proof (PipelineEpochBoot.first _ _ _ _ q k i L N Q ltac:(lia) (proj1 (proj2 D))) as Start.
 unfold scan. apply existsb_exists. exists i. split;[apply in_seq;lia|].
 apply existsb_exists. exists k. split;[apply in_seq;lia|].
 apply existsb_exists. exists l. split;[apply in_seq;lia|].
 apply existsb_exists. exists r. split;[apply in_seq;lia|].
 unfold pair. rewrite !andb_true_iff,!negb_true_iff,Nat.eqb_neq,Z.eqb_neq.
 refine (conj (conj (conj (conj U A) (follows _ _ _ _ _ _ D Tr)) (follows _ _ _ _ _ _ F Tl)) _).
 apply orb_true_iff.
 destruct X as (a&_&_&[[(p&u&V&_&(_&_&C&_)&_&z&Z0&_&Z1) _]|[Y _]]).
 - pose proof (PipelineEpochBoot.first _ _ _ _ q u p L N Q ltac:(lia) C) as H.
   left. rewrite !andb_true_iff,!Nat.leb_le. split;[lia|].
   exact (proj1 (window _ _ _ _ _ _ _ 13%nat L I (proj1 D) Tr B ltac:(lia))).
 - right. rewrite !andb_true_iff,!Nat.leb_le. split;[lia|].
   exact (proj1 (window _ _ _ _ _ _ _ 14%nat L I (proj1 D) Tr B ltac:(lia))).
Qed.
From Huma Require Import HumaDutPipelinePulseCheck.
Import PipelineLoadHazard PipelineLoadEqual PipelinePulseCheck WbRobRetained.
Definition bad (s:nat->IFF) j q:=
 let st:=fst(s(S(S j))) in
 NpcDeepLdAg.sent st q && (NpcDeepLdKeep.state st q =? 9) && conflict st q.
Definition alarm s h:=existsb (fun j=>existsb (fun u=>bad s j (Z.of_nat u)) (seq 0 64))
 (seq 0 (h-2)).
Definition evidence env s h:=exists j q,(S(S j)<h)%nat /\ 0<=q<64 /\ bad s j q=true /\
 (incident env s j q \/ (wraps env s j q /\ scan s q j=true /\ delay s j)).
Lemma locate init env s h:
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h ->
 alarm s h=true -> evidence env s h.
Proof.
 intros L N A. apply existsb_exists in A as (j&T&A). apply in_seq in T.
 apply existsb_exists in A as (u&Q&A). apply in_seq in Q. set (q:=Z.of_nat u) in *.
 assert (R:0<=q<64) by (unfold q;lia).
 exists j,q. split;[lia|]. split;[exact R|]. split;[exact A|].
 unfold bad in A;cbv zeta in A. rewrite !andb_true_iff,Z.eqb_eq,conflict_spec in A.
 destruct A as [[V B] D].
 pose proof (prefix _ _ _ _ (S(S j)) L ltac:(lia)) as K.
 destruct (trace init env s j q K ltac:(intros a b H;apply N;lia) R V B D) as [U [M|W]].
 - left. exact (conj V (conj B (conj D (conj U M)))).
 - right. assert (X:wraps env s j q) by exact (conj V (conj B (conj U W))).
   pose proof (DutEdge.previous _ _ _ _ K) as P.
   assert (Y:StqFastTypeQPlain.no_atomic s (S j)) by (intros a b H;apply N;lia).
   exact (conj X (conj (found _ _ _ _ _ P Y R X) (necessary _ _ _ _ _ P Y R X))).
Qed.
Lemma clear env s h:alarm s h=false -> PipelineLoadHazard.clean env s h.
Proof.
 intros A j q T Q.
 assert (B:bad s j q=false).
 { destruct (bad s j q) eqn:C;[|reflexivity]. exfalso.
   apply Bool.diff_true_false. transitivity (alarm s h);[symmetry|exact A].
   apply existsb_exists. exists j. split;[apply in_seq;lia|].
   apply existsb_exists. exists (Z.to_nat q). split;[apply in_seq;lia|].
   rewrite Z2Nat.id by lia. exact C. }
 assert (G:NpcDeepLdAg.sent (fst(s(S(S j)))) q=true ->
   NpcDeepLdKeep.state (fst(s(S(S j)))) q=9 -> ~different (fst(s(S(S j)))) q).
 { intros V F D. apply Bool.diff_true_false. transitivity (bad s j q);[symmetry|exact B].
   unfold bad;cbv zeta. rewrite !andb_true_iff,Z.eqb_eq,conflict_spec. auto. }
 split;[intros (V&F&D&_);exact (G V F D)|intros (V&F&_);exact (G V F)].
Qed.
End PipelineEpochScan.
