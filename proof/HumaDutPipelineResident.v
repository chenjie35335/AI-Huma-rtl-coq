From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneRecovery HumaDutRobDoneCapacity HumaDutRobDoneOccupancy
 HumaDutRobDoneSpan HumaDutRobDoneStep HumaDutRobDoneCursor HumaDutRobDoneProgress
 HumaDutRobDoneRetention HumaDutRobDoneAllocation HumaDutRobDoneEnqueue
 HumaDutWbRobEdge HumaDutRetire.
From Huma Require Import HumaDutRobDoneOrigin HumaDutRobDoneRoom HumaDutWbRobRetained HumaDutMatchDecodeBus HumaDutMatchPipeEdge.
From Huma Require Import HumaDutNpcDeepLifeWindow HumaDutRobDoneHistory HumaDutWbRobGeneration.
Module PipelineResident.
Import RobRecover RobOccupancy WbRobRetained NpcDeepLifeWindow.
Lemma backward init env s q n:
 DutTrace.legal init env s (S q) -> running env s q ->
 live (fst(s(S q))) n -> holds (fst(s q)) n.
Proof.
 intros L R (y&Y&E) x X D.
 destruct (next _ _ _ _ L R) as (V&B&M&C).
 rewrite (RobOrigin.move _ _ _ M) in E.
 unfold RobCapacity.valid in V. unfold RobCapacity.bounded in B.
 set (st:=fst(s q)) in *.
 assert (T:0<=used st+y<128).
 { destruct (flag st 57664) eqn:G;[|lia].
   destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
   pose proof (suspended d st H G). unfold offset in C.
   pose proof (Z.mod_pos_bound (redirect st - RobCursor.head st) 128 ltac:(lia)). lia. }
 assert (A:x=used st+y).
 { destruct (Z.lt_trichotomy x (used st+y)) as [U|[U|U]];[|exact U|].
   - exfalso. apply (RobProgress.distinct st x (used st+y) ltac:(lia) ltac:(lia)). congruence.
   - exfalso. apply (RobProgress.distinct st (used st+y) x ltac:(lia) ltac:(lia)). congruence. }
 destruct (flag st 57664) eqn:G;[|lia].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 pose proof (suspended d st H G). lia.
Qed.
Theorem held init env s a j n :
 DutTrace.legal init env s j -> RobHistory.continuous env s a j n ->
 forall q,(a<=q<j)%nat -> holds (fst(s q)) n.
Proof.
 intros L (_&F&_) q Q. destruct (F q Q) as (P&A&_&Y).
 refine (backward init env s q n (prefix _ _ _ _ (S q) L ltac:(lia)) _ Y).
 split;[|exact A]. destruct P as [_ P]. change (sfind 2 (env q)=value 1 1) in P.
 unfold MatchDecodeBus.powered,flag,word. rewrite P. reflexivity.
Qed.
Theorem generation init env s j n t m :
 DutTrace.legal init env s j -> WbRobGeneration.origin env s j n t m ->
 forall q,(S t<=q<j)%nat -> holds (fst(s q)) n.
Proof. intros L O. exact (held _ _ _ _ _ _ L (proj1 O)). Qed.
End PipelineResident.
