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
From Huma Require Import HumaDutPipelineLoadConsensus HumaDutPipelineWakeFind
 HumaDutStqFastTypeQBWakeStart HumaDutStqFastTypeQBWakeBroadcast HumaDutWbRobRetained
 HumaDutRobDoneCursor HumaDutRobDoneBase HumaDutRobDoneIndex HumaDutStateNextLocal
 HumaDutStqFastTypeQBHeldOnceEdge HumaDutLoadCore HumaDutReadZero.
Module PipelinePulseCheck.
Import PipelineLoadEqual PipelineWakeFind StqFastTypeQBWakeBroadcast LoadLogic WbRobRetained.
Definition conflict st q :=
 let xs:=NpcDeepLdIqLsuPriority.inputs st q in
 existsb (fun a=>existsb (fun b=>negb (payload st a =? payload st b)) xs) xs.
Lemma conflict_spec st q:conflict st q=true <-> different st q.
Proof.
 unfold conflict,different. rewrite existsb_exists.
 split.
 - intros (a&A&H). apply existsb_exists in H as (b&B&D).
   exists a,b. rewrite negb_true_iff,Z.eqb_neq in D. auto.
 - intros (a&b&A&B&D). exists a. split;[exact A|]. apply existsb_exists.
   exists b. rewrite negb_true_iff,Z.eqb_neq. auto.
Qed.
Definition owns (s:nat->IFF) a v n:=
 let st:=fst(s a) in
 (n<?128)%nat && ((Z.of_nat n - RobCursor.head st) mod 128 <? Done.count st) &&
 negb (RobIndex.phy_pending st n =? 0) && negb (recorded_tag st n =? 0) &&
 (recorded_tag st n =? v) && Z.testbit (RobIndex.phy_pending st n) 0.
Lemma owns_spec s a v n:owns s a v n=true <-> StqFastTypeQBWakeStart.owner s a v n.
Proof.
 unfold owns,StqFastTypeQBWakeStart.owner,StqFastTypeQBHeldOnceEdge.has,
  StateNextLocal.reserved,StateNextLocal.active,StateNextLocal.in_window.
 rewrite !andb_true_iff,!negb_true_iff,!Z.eqb_neq,Z.eqb_eq,Z.ltb_lt,Nat.ltb_lt. tauto.
Qed.
Definition woke (s:nat->IFF) t v p n i :=
 (0<?p)%nat && ((i<?4)%nat || (14<=?i)%nat) &&
 flag (fst(s p)) (ReadZero.id (live (lane i))) && (Bus.pick (fst(s p)) 7 (tag (lane i)) =? v) &&
 owns s (S p) v n && forallb (fun a=>owns s a v n) (seq (S p) (S t-p)).
Lemma woke_spec s t v p n i:woke s t v p n i=true <-> pulse s t v p n i.
Proof.
 unfold woke,pulse. rewrite !andb_true_iff,orb_true_iff,!Nat.ltb_lt,Nat.leb_le,Z.eqb_eq,
   owns_spec,forallb_forall.
 split.
 - intros [[[[[P I] F] E] A] B]. refine (conj P (conj I (conj F (conj E (conj A _))))).
   intros a U. apply owns_spec. apply B. apply in_seq. lia.
 - intros (P&I&F&E&A&B). split;[tauto|]. intros a U. apply owns_spec. apply B. apply in_seq in U. lia.
Qed.
(* Iterate over 64 slots and recover n from the slot rather than testing 128
   possible owners. Only inspect the version history for unequal data. *)
Definition bad (s:nat->IFF) t v p i :=
 let a:=stamp p i in let st:=fst(s a) in
 (17<=?a)%nat && existsb (fun b=>let q:=Z.of_nat b in
  NpcDeepLdAg.sent st q && (NpcDeepLdKeep.state st q=?9) &&
  conflict st q && woke s t v p (Z.to_nat (LdOwnerRead.index st q)) i) (seq 0 64).
Definition check s t v k :=
 forallb (fun p=>forallb (fun i=>negb (bad s t v p i)) (seq 0 18)) (seq 0 k).
Lemma port s t v p i:bad s t v p i=false <->
 forall n,pulse s t v p n i -> (17<=stamp p i)%nat ->
 PipelineLoadConsensus.agrees (fst(s(stamp p i))) n.
Proof.
 unfold bad. rewrite <-not_true_iff_false,andb_true_iff,Nat.leb_le,existsb_exists.
 split.
 - intros A n P T q Q V I B D. apply A. split;[exact T|]. exists (Z.to_nat q).
   split;[apply in_seq;lia|]. rewrite Z2Nat.id by lia.
   rewrite !andb_true_iff,Z.eqb_eq,conflict_spec,woke_spec,I,Nat2Z.id. auto.
 - intros H [T [b [R A]]]. apply in_seq in R. cbv zeta in A.
   rewrite !andb_true_iff,Z.eqb_eq,conflict_spec,woke_spec in A.
   destruct A as [[[V B] D] P]. refine (H _ P T (Z.of_nat b) ltac:(lia) V _ B D).
   unfold LdOwnerRead.index. rewrite Z2Nat.id;[reflexivity|apply Z.mod_pos_bound;lia].
Qed.
Theorem exact_check s t v k : check s t v k=true <->
 forall p n i,(p<k /\ i<18)%nat -> pulse s t v p n i -> (17<=stamp p i)%nat ->
 PipelineLoadConsensus.agrees (fst(s(stamp p i))) n.
Proof.
 unfold check. rewrite forallb_forall. split.
 - intros C p n i R. specialize (C p ltac:(apply in_seq;lia)).
   rewrite forallb_forall in C. specialize (C i ltac:(apply in_seq;lia)).
   rewrite negb_true_iff,port in C. exact (C n).
 - intros H p P. rewrite forallb_forall. intros i I. apply in_seq in P,I.
   rewrite negb_true_iff,port. intros n. apply H. lia.
Qed.
End PipelinePulseCheck.
