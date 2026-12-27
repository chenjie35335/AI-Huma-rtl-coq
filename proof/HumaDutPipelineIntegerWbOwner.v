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

From Huma Require Import HumaDutWbRobRetained HumaDutRobDonePhysical.

From Huma Require Import HumaDutNpcDeepLifeWindow.

From Huma Require Import HumaDutNpcDeepLifeWindow.

From Huma Require Import HumaDutNpcDeepLdIqLsuConsistent HumaDutStateNextProducer
 HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutEdge HumaDutPriority HumaDutRobDonePhysical HumaDutRobDoneRecovery
 HumaDutNpcDeepLdIqLsuStable.
From Huma Require Import HumaDutNpcDeepLdIqLsuAge HumaDutNpcDeepLdIqVersion HumaDutNpcDeepTagUnited
 HumaDutFrontRetired HumaDutStqDataVersion HumaDutWbRobNonzero.

From Huma Require Import HumaDutStqFastTypeQBWakeStart HumaDutNpcDeepTagMarked
 HumaDutPipelineCarryAge HumaDutCsrPathIqMoveIdle HumaDutNpcDeepLdIqLsuVersion
 HumaDutStqFastTypeQBHeldTime HumaDutStqFastTypeQBHeldOnceEdge HumaDutCsrPathIqPairUnique
 HumaDutRobDoneOrigin.
From Huma Require Import HumaDutStqFastTypeQBHeldSeedOwner HumaDutStqFastHistory
 HumaDutStqFastTypeQBHeldWaiting HumaDutWbRobCommit HumaDutStqDataProducer HumaDutArbReplay.
From Huma Require Import HumaDutStqFastTypeQBHeldTime.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutNpcDeepLdAg HumaDutStateNextProducer.
From Huma Require Import HumaDutLdOwnerRead.
From Huma Require Import HumaDutNpcDeepLdIqLsuSpan HumaDutStqFastTypeQPlain HumaDutWbRobRetained
 HumaDutNpcDeepLdDistinct HumaDutCsrPathIqLoadPending HumaDutNpcDeepLdWindow HumaDutNpcDeepLdIssue
 HumaDutNpcDeepTagUnited HumaDutFrontRetired.
From Huma Require Import HumaDutNpcDeepLdIqLsuClean.
From Huma Require Import HumaDutRobDoneHistory HumaDutRobDonePhysical HumaDutPriority HumaDutEdge.
From Huma Require Import HumaDutCsrPathIqFault HumaDutRobDoneSpan.
From Huma Require Import HumaDutNpcDeepLdIqLsuRetire HumaDutNpcDeepLdIqLsuSpan
 HumaDutNpcDeepLdIqLsuStableData HumaDutNpcDeepLdIqLsuPriority HumaDutNpcDeepLdIqLsuWbp
 HumaDutNpcDeepLdIqLsuPick HumaDutNpcDeepLdKeep HumaDutNpcDeepLdIqLsuStable.
From Huma Require Import HumaDutNpcDeepLdIqLsuMux HumaDutNpcDeepLdIqLsuCapture HumaDutExLoadQueue HumaDutNpcDeepLdIqLsuDirect HumaDutNpcDeepLdFree.
From Huma Require Import HumaDutPipelineWakeEarly.
Module PipelineIntegerWbOwner.
Import WbRobRetained StqDataVersion NpcDeepLdIqLsuConsistent StqFastTypeQBWakeStart PipelineWakeEarly.
Definition retired (env:nat->State) (s:nat->IFF) h p n:=
 exists j i a,(j<h)%nat /\ Priority.event (env j) (env (S j)) (fst(s j)) i /\
 (flag (fst(s j)) 89879=false \/ (S i<RobSpan.count (fst(s j)))%nat) /\
 n=RobPhysical.index (fst(s j)) i /\ RobHistory.continuous env s a j n /\ (a<p<j)%nat.
Lemma owner init env s j i t m p n r z k :
 DutTrace.legal init env s (S j) -> Priority.event (env j) (env(S j)) (fst(s j)) i ->
 (i<8)%nat -> StqFastTypeQPlain.no_atomic s (S j) ->
 WbRobNonzero.allocated_lane s j (RobPhysical.index (fst(s j)) i) t m ->
 0<r<32 -> (0<p<k /\ k<j)%nat ->
 let v:=version (fst(s j)) j i r in snd v<>0 ->
 StateNextProducer.mem_result (fst(s p)) n (snd v) z ->
 interval s p t (snd v) n -> retired env s (S j) p n.
Proof.
 intros L E I N D R T v NZ M O.
 destruct (lt_dec t p) as [P|P].
 - destruct (NpcDeepLdIqLsuVersion.earlier init env s j i t m p n r z L E I N D R ltac:(lia)
      NZ M) as (a&b&A&Y).
   pose proof (NpcDeepLdIqVersion.generation _ _ _ _ _ _ _ L E I N D) as G.
   destruct (NpcDeepLdIqLsuAge.retired_after init env s j i (S t) m (S a) b p n (snd v) z L N E G Y ltac:(lia) A M)
     as (h&d&Time&Ev&W&Idx&Live).
   pose proof (bounded (fst(s j)) j i r) as H0. fold v in H0.
   pose proof (proj1 (proj1 A)) as V0.
   exists h,d,(S a). refine (conj _ (conj Ev (conj W (conj Idx (conj Live _)))));lia.
 - specialize (O ltac:(lia)).
   pose proof (proj1 (proj1 D)) as TJ.
   pose proof (NpcDeepLdIqVersion.generation _ _ _ _ _ _ _ L E I N D) as G.
   destruct (CsrPathIqMoveIdle.original _ _ _ p n (prefix _ _ _ _ p L ltac:(lia))
    ltac:(lia) (proj1 (proj1 (O p ltac:(lia))))) as (a&b&x&f&A&_).
   pose proof (proj1 (proj1 A)) as V0.
   pose proof (proj1 (NpcDeepTagUnited.maintained _ _ _ _ L N (FrontRetired.pending _ _ _ _ L N))) as Dir.
   pose proof (NpcDeepTagMarked.source init env s (S t) (S a) n b
     (prefix _ _ _ _ (S t) L ltac:(lia)) ltac:(intros y Y;apply Dir;lia) ltac:(lia) (proj2 A)) as H.
   assert (Res:forall y,(p<=y<=S t)%nat -> RobRecover.resident (fst(s y)) n)
     by (intros y Y;exact (PipelineCarryAge.current _ _ (proj1 (proj1 (proj1 (O y Y)))))).
   assert (B:unallocated s (S(S a)) (S t) n).
   { intros y Y. destruct (lt_dec y p).
     - apply (proj2 (proj2 (proj1 A)));lia.
     - destruct (Res y ltac:(lia)) as [V W]. exact (NpcDeepLifeWindow.occupied _ _ _ _ _
         (prefix _ _ _ _ (S y) L ltac:(lia)) ltac:(lia) W V). }
   specialize (H B (Res (S t) ltac:(lia))).
   destruct (NpcDeepLdIqLsuAge.retired_span init env s j i (S t) m (S a) b p n (snd v) z (S t)
      L N E G ltac:(left;lia) ltac:(lia) H M) as (h&d&Time&Ev&W&Idx&Live).
   pose proof (bounded (fst(s j)) j i r) as H0. fold v in H0.
   exists h,d,(S a). refine (conj _ (conj Ev (conj W (conj Idx (conj Live _)))));lia.
Qed.
End PipelineIntegerWbOwner.
