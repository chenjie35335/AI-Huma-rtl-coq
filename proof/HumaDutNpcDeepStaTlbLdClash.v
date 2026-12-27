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
From Huma Require Import HumaDutNpcDeepLdIqClash HumaDutNpcDeepLdState HumaDutNpcDeepLdKeep
 HumaDutNpcDeepLdIssue HumaDutCsrPathIqLoadPending HumaDutNpcDeepLdWindow HumaDutNpcDeepTagUnited HumaDutFrontRetired
 HumaDutRobDonePhysical HumaDutRobDoneAllocation HumaDutWbRobRetained HumaDutStqFastTypeQPlain
 HumaDutStqFastTypeQOrigin HumaDutStqFastTypeQLink HumaDutWbRobEnqueue HumaDutLdOwnerOrigin
 HumaDutNpc HumaDutLdOwnerRead HumaDutMatchPath.
Module NpcDeepStaTlbLdClash.
Import StqFastTypeQBPayload StqFastTypeQBPayloadAge.
Lemma same init env s j i a b t q:
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 span env s j i a b -> (a<t<j)%nat -> 0<=q<64 ->
 NpcDeepLdState.busy (fst(s t)) q=true -> LdOwnerRead.index (fst(s t)) q=rob s j i ->
 Npc.ty (fst(s j)) i=5 \/ Npc.ty (fst(s j)) i=18.
Proof.
 intros L N [P B] T Q V X.
 destruct (NpcDeepTagUnited.maintained _ _ _ _ L N (FrontRetired.pending _ _ _ _ L N)) as [Dr [_ Fs]].
 pose proof (NpcDeepLdIssue.maintained _ _ _ _ _ L Q Dr Fs (CsrPathIqLoadPending.closes _ _ _ _ L N)) as Act.
 set (n:=RobPhysical.index (fst(s j)) i) in *. change (LdOwnerRead.index (fst(s t)) q=Z.of_nat n) in X.
 destruct (NpcDeepLdWindow.generation _ _ _ _ q t n L ltac:(lia) Q Act V X) as [u [W [_ U]]].
 destruct P as [[_ [_ G]] [R [_ [C [Y _]]]]].
 pose proof (MatchPath.earlier _ _ _ _ t L (Nat.lt_le_incl _ _ (proj2 T))) as D.
 destruct (NpcDeepLdWindow.allocation _ _ _ _ _ _ _ D Q W X) as [M F].
 assert (A:a=u).
 { pose proof (proj1 W) as S. destruct (Nat.lt_trichotomy a u) as [J|[J|J]];[|exact J|].
   - exact (False_rect _ (Bool.diff_true_false (eq_trans (eq_sym F) (G u ltac:(lia))))).
   - exact (False_rect _ (Bool.diff_true_false (eq_trans (eq_sym R) (U a ltac:(lia))))). }
 subst u. destruct (NpcDeepLdIqClash.owner _ _ _ _ _ _ _ D Q W X) as [m [[[I E] K] Z]].
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ a L ltac:(lia))) as [d H].
 assert (H0:StqFastTypeQLink.choice (fst(s a)) n=Some m).
 { apply (proj2 (RobAllocation.choice_hit d _ H (n mod 8) 8 m ltac:(lia))).
   split;[exact I|]. apply RobAllocation.match_lane. split;[exact E|]. now rewrite K,Nat2Z.inj_mod. }
 fold n in C. rewrite H0 in C. inversion C;subst m. rewrite Y. exact Z.
Qed.
End NpcDeepStaTlbLdClash.
