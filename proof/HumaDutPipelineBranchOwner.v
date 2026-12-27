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
From Huma Require Import HumaDutFrame.
Import Frame.
From Huma Require Import HumaDutSlots.

From Huma Require Import HumaDutLoadCore.

Import LoadLogic.

From Huma Require Import HumaDutPriority HumaDutEdge.

From Huma Require Import HumaDutNpcNextOrigin HumaDutWbRobRetained.

From Huma Require Import HumaDutRobDonePhysical HumaDutRobDoneProgress.
From Huma Require Import HumaDutNpcDeepRecord.
From Huma Require Import HumaDutMatchReplay HumaDutMatchRobPath HumaDutLdEnable.

From Huma Require Import HumaDutNpcDeepRob HumaDutNpcDeepRaw HumaDutStqFastTypeLink.
From Huma Require Import HumaDutNpcDeepIqHistory HumaDutNpcDeepIqLatest HumaDutGprOrigin
 HumaDutRobDonePhysical HumaDutNpcDeepInverse HumaDutMatchDecodeBus.

From Huma Require Import HumaDutNpcDeepPickAssignment HumaDutRobDonePort HumaDutMatchRobPath.
From Huma Require Import HumaDutNpcDeepPickUnique HumaDutWbRobEnqueue.

From Huma Require Import HumaDutNpcDeepEpochEarlier.

From Huma Require Import HumaDutNpcDeepJointLaunch.

From Huma Require Import HumaDutSharedIssue HumaDutFrontRetired HumaDutStqFastTypeQNoA HumaDutWbRobOrdinary HumaDutWbRobNonzero HumaDutNpcDeepIqLatest HumaDutNpcDeepPickUnique HumaDutGprOriginCommit HumaDutGprOriginMatch HumaDutSlots HumaDutMatchReplay HumaDutNpcDeepInverse HumaDutNpcDeepRaw HumaDutPipelineBranch HumaDutLdEnable HumaDutStqFastTypeLink.
From Huma Require Import HumaDutNpcDeepVector HumaDutGuard HumaDutNpcDeepRecord HumaDutNpcNextOrigin HumaDutNpcDeepRob HumaDutNpcDeepIqHistory HumaDutRobDoneProgress HumaDutMatchRobPath.
Module PipelineBranchOwner.
Theorem origin init env s j k l :
 DutTrace.legal init env s (S j) ->
 let i:=Slots.slot (env(S j)) in let old:=fst(s j) in
 Priority.event (env j) (env(S j)) old i ->
 StqFastTypeQNoA.rv32im s j -> LdEnable.trap old=false ->
 let x:=MatchReplay.dispatched s j i in NpcDeepVector.legal (x mod 128) ->
 NpcDeepRecord.source s j old i (S k) l ->
 exists t m,WbRobNonzero.allocated_lane s j (RobPhysical.index old i) t m /\
 NpcDeepIqHistory.path s t m k l /\
 (forall q,(S t<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true) /\
 GprOrigin.source s j i=WbRobOrdinary.packet s t m /\
 x=GprOriginMatch.insn (WbRobOrdinary.packet s t m) /\
 StqFastTypeLink.kind (WbRobOrdinary.packet s t m)=NpcDeepRaw.classify (x mod 128).
Proof.
 intros L i old E N T x V O.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (FrontRetired.history _ _ _ _ P N) as H0.
 destruct (proj2 (SharedIssue.derive _ _ _ _ P H0)) as [F G].
 destruct (PipelineBranch.classify _ _ _ _ L E N T V) as [Ty C].
 fold old i x in Ty,C.
 destruct (RobPhysical.event _ _ _ _ _ L E) as (I&R&_).
 pose proof (proj1 (RobPort.coordinates _ _ R I)) as Bound.
 pose proof (GprOriginCommit.dispatched _ _ _ _ i L I E (SharedIssue.consistent _ _ _ _ i P (or_intror H0))) as X0.
 fold x in X0.
 destruct (NpcDeepRob.decoded _ _ _ _ i L I E C) as (_&Y0&_).
 assert (NZ:GprOrigin.source s j i<>0).
 { intro Z. rewrite X0,Z in V. destruct V as [V|[V|V]];discriminate. }
 destruct (NpcDeepRecord.retired _ _ _ _ _ _ _ L E C O) as (A & T0 & _).
 fold old in T0. rewrite <- (RobProgress.index old i) in T0.
 destruct (NpcNextOrigin.source _ _ _ _ _ O) as (K&U&Hit&_).
 pose proof (WbRobRetained.prefix _ _ _ _ (S k) L ltac:(lia)) as Lk.
 destruct (NpcDeepEpochEarlier.launch _ _ _ _ _ _ Lk Hit) as (_ & K0 & _).
 pose proof (proj1 (NpcDeepJointLaunch.issued _ _ _ _ l Lk
  ltac:(intros p Q;apply F;lia) ltac:(intros p Q;apply G;lia) K0 A)) as X.
 rewrite T0,Nat2Z.id in X.
 destruct X as (t&m&[[[H [Z Y]] J] M]&D).
 assert (W:NpcDeepPickUnique.allocated s j (RobPhysical.index old i) t m).
 { split;[|exact M]. split;[|exact J]. split;[lia|]. split;[exact Z|].
   intros p Q. destruct (Nat.lt_ge_cases p (S k));[apply Y|apply U];lia. }
 destruct (NpcDeepIqLatest.newest s j (RobPhysical.index old i) NZ) as (u&v&Route&B&Eq&Run).
 destruct (NpcDeepPickUnique.unique _ _ _ _ _ _ _ (conj Route B) W) as [-> ->].
 change (GprOrigin.source s j i=WbRobOrdinary.packet s t m) in Eq.
 rewrite Eq in X0. unfold NpcDeepRob.packet in Y0. rewrite Eq in Y0.
 assert (Y1:StqFastTypeLink.kind (WbRobOrdinary.packet s t m)=NpcDeepRaw.classify (x mod 128))
    by exact (eq_trans (eq_sym Y0) Ty).
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S t) P ltac:(lia))) as [d Ob].
 destruct (proj1 (WbRobEnqueue.allocation _ _ _ _ Ob Bound) (conj Z J)) as (a&A0&J0).
 change (MatchDecodeBus.row m=MatchDecodeBus.row a) in J0.
 apply (f_equal MatchRobPath.index) in J0.
 rewrite (NpcDeepPickAssignment.table _ M),(NpcDeepPickAssignment.table _ (proj1 (proj1 A0))) in J0. subst a.
 exists t,m. split;[exact (conj (proj1 Route) A0)|].
 split;[|exact (conj Run (conj Eq (conj X0 Y1)))].
 refine (NpcDeepPickAssignment.recover init env s j _ t m k l P Bound ltac:(lia) M Route _ D).
 change (NpcDeepInverse.branch (StqFastTypeLink.kind (WbRobOrdinary.packet s t m))=true).
 rewrite Y1. unfold NpcDeepRaw.classify.
 destruct (x mod 128 =? 99),(x mod 128 =? 103);reflexivity.
Qed.
End PipelineBranchOwner.
