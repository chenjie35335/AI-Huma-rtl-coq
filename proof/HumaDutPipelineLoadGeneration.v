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
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots.
Import Frame Bus.
From Huma Require Import HumaDutPriority HumaDutEdge.

From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutStqFastTypeQNoA.

From Huma Require Import HumaDutPipelineLoadReport HumaDutStqFastTypeStore HumaDutIrqWinner.

From Huma Require Import HumaDutPipelineLoadPayload.
From Huma Require Import HumaDutStqDataVersion HumaDutAddMove.
From Huma Require Import HumaDutExLoadAgHistory HumaDutExLoadAgIssue HumaDutExLoadLast
 HumaDutExLoadRetire HumaDutPipelineLoadEffective HumaDutPipelineLoadPaHistory HumaDutWbRobRetained.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutLdOwnerRead.

From Huma Require Import HumaDutPipelineLoadPaRoute HumaDutPipelineLoadAgOwner
 HumaDutPipelineLoadAgSent HumaDutPipelineLoadAgLatch HumaDutPipelineLoadAgStay HumaDutCsrPathFlow
 HumaDutRobDonePhysical HumaDutRobDonePort HumaDutGprOriginLink HumaDutGprLastOp
 HumaDutStqFastTypeRetire HumaDutWbRobNonzero HumaDutGprPositive HumaDutWbRobOrdinary
 HumaDutOrdinaryEntry HumaDutStqWrite.
From Huma Require Import HumaDutLoadCore HumaDutGuard HumaDutPipelineLoadPfEdge HumaDutPipelineLoadPfFold HumaDutRobFlags HumaDutSqNextFields HumaDutRobDoneCursor HumaDutRobDonePort HumaDutSqNextEntries HumaDutWbRobRest HumaDutDest HumaDutExLoadTimeline HumaDutWbRobEdge HumaDutRobDonePhysical.
From Huma Require Import HumaDutLdEnable.
From Huma Require Import HumaDutPipelineLoadPfRetire HumaDutPipelineLoadReady
 HumaDutPipelineLoadResidual HumaDutPipelineExtend HumaDutLdOwnerHistory
 HumaDutLdOwnerRead HumaDutLdOwnerOrigin HumaDutLdOwnerWinner HumaDutNpcDeepLdBrPush
 HumaDutWbRobNonzero HumaDutWbRobOwned HumaDutWbRobOwner HumaDutWbRobLatest
 HumaDutContNextGate HumaDutEdgeRetire HumaDutLdEnable HumaDutWbRobEnqueue.
From Huma Require Import HumaDutWbRobGeneration HumaDutFrontRetired HumaDutRetire
 HumaDutRobDoneHistory HumaDutNpcDeepTagUnited.
Module PipelineLoadGeneration.
(* Recover the epoch from the same enqueue lane as the final load.
   The LDQ and ROB number alone would not identify that generation. *)
Lemma dispatch init env s k q n t m :
 DutTrace.legal init env s k -> 0<=q<64 ->
 LdOwnerHistory.latest s k q=Some (S t) ->
 LdOwnerRead.index (fst(s k)) q=Z.of_nat n ->
 WbRobNonzero.allocated_lane s (S k) n t m ->
 LdOwnerRead.owner_flag (fst(s k)) q=snd (LdOwnerOrigin.assigned (fst(s(S t))) m).
Proof.
 intros L Q Last Index A.
 destruct (LdOwnerWinner.recent _ _ _ _ _ _ L Q Last) as [r [V _]].
 destruct (proj1 (LdOwnerHistory.most_recent _ _ _ _) Last) as [K _].
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia))) as [d H].
 destruct (NpcDeepLdBrPush.dispatch _ _ H _ _ Q V) as [l [B [D _]]].
 assert (Y:LdOwnerHistory.identity (fst(s k)) q=LdOwnerOrigin.assigned (fst(s(S t))) l).
 { rewrite (LdOwnerHistory.reconstructed _ _ _ _ _ L Q).
   unfold LdOwnerHistory.provenance. now rewrite Last. }
 assert (F:WbRobEnqueue.targets (fst(s(S t))) n l).
 { exact (conj B (eq_trans (f_equal fst (eq_sym Y)) Index)). }
 pose proof (WbRobEnqueue.same _ _ _ _ _ H F (proj2 A)) as U.
 subst l. exact (f_equal snd Y).
Qed.
Lemma selected init env s j k b :
 DutTrace.legal init env s (S j) ->
 let i:=Slots.slot (env(S j)) in let old:=fst(s j) in
 Priority.event (env j) (env(S j)) old i -> StqFastTypeQNoA.rv32im s j ->
 LdEnable.valid old i=true ->
 ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 exists t m, WbRobNonzero.allocated_lane s j (RobPhysical.index old i) t m /\
  LdOwnerRead.owner_flag (fst(s k)) (ExLoadAgIssue.slot (fst(s k)) b)=
  snd (LdOwnerOrigin.assigned (fst(s(S t))) m).
Proof.
 intros L i old E N V Fin.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (PipelineLoadReady.decoded _ _ _ _ L E N V) as [Tr Code].
 pose proof (proj1 (PipelineLoadPfRetire.by_opcode _ _ _ _ L E N Tr Code k b Fin)) as W.
 destruct (RobPhysical.event _ _ _ _ _ L E) as (I & B & _).
 pose (n:=RobPhysical.index old i).
 pose proof (proj1 (RobPort.coordinates _ _ B I)) as J. fold i old n in J,W.
 assert (NZ:GprOrigin.source s j i<>0) by (intro Z;fold i in Code;rewrite Z in Code;discriminate).
 assert (Tag:ExLoadRetire.robno old i=Z.of_nat n).
 { destruct j;[contradiction|]. exact (eq_trans (GprOriginLink.row_id _ _ _ _ _ P I)
     (GprOriginLink.retained _ _ _ _ n P J NZ)). }
 rewrite Tag in Fin. destruct Fin as [T [_ U]].
 pose proof (WbRobRetained.prefix _ _ _ _ (S k) P ltac:(lia)) as Lk.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as NA.
 assert (NK:StqFastTypeQPlain.no_atomic s (S k)) by (intros t l H;apply NA;lia).
 destruct (PipelineLoadAgOwner.writer _ _ _ _ _ _ Lk NK W) as (h&m&a&l&Pa&Alloc&_).
 pose proof (DutEdge.previous _ _ _ _ Lk) as K.
 destruct (ExLoadAgIssue.owner _ _ _ _ _ _ K W) as [Q X].
 exists h,m. split.
 - destruct Alloc as [[T0 [Y No]] M]. split;[|exact M]. split;[lia|]. split;[exact Y|].
   intros u R. destruct (le_lt_dec (S k) u) as [Gt|Lt];[|apply No;lia].
   destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ u P ltac:(lia))) as [d H].
   exact (PipelineLoadAgStay.kept _ _ _ H J (U u ltac:(lia))).
 - exact (dispatch _ _ _ _ _ _ _ _ K Q (proj1 Pa) X Alloc).
Qed.
Theorem owner init env s j i k b :
 DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j -> (i<8)%nat ->
 ContGate.rst (fst(s j))=true -> LdEnable.valid (fst(s j)) i=true ->
 ExLoadLast.final s j (ExLoadRetire.robno (fst(s j)) i) k b ->
 exists t m,WbRobNonzero.allocated_lane s j (RobPhysical.index (fst(s j)) i) t m /\
 LdOwnerRead.owner_flag (fst(s k)) (ExLoadAgIssue.slot (fst(s k)) b)=snd (LdOwnerOrigin.assigned (fst(s(S t))) m).
Proof.
 intros L N I R V Fin.
 assert (X:EdgeRetire.rob_valid (fst(s j)) i=1).
 { unfold LdEnable.valid in V. rewrite !andb_true_iff,Z.eqb_eq in V. exact (proj1 (proj1 V)). }
 destruct (PipelineExtend.extend _ _ _ _ _ L N I R X) as (e&u&K&B&E&Y&Z).
 pose proof (fun a A=>proj1 (Z a A)) as Eq.
 pose proof (selected _ _ _ _ k b K) as H. cbv zeta in H. rewrite Y in H.
 specialize (H E B). rewrite (Eq j ltac:(lia)) in H.
 destruct (H V (proj2 (PipelineLoadResidual.final s u j _ _ _ Eq) Fin)) as (t&m&A&D).
 pose proof (proj1 (proj1 A)) as T.
 exists t,m. split.
 - destruct A as [[_ [W U]] F]. split.
   + split;[exact T|]. split.
     * unfold WbRobOwner.allocated in W. rewrite Eq in W by lia. exact W.
     * intros p P. specialize (U p P). rewrite Eq in U by lia. exact U.
   + unfold WbRobOwned.issued in F. rewrite Eq in F by lia. exact F.
 - rewrite !Eq in D by (pose proof (proj1 Fin);lia). exact D.
Qed.
Theorem origin init env s j i k b :
 DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j -> (i<8)%nat ->
 ContGate.rst (fst(s j))=true -> LdEnable.valid (fst(s j)) i=true ->
 ExLoadLast.final s j (ExLoadRetire.robno (fst(s j)) i) k b ->
 exists t m,WbRobGeneration.origin env s j (RobPhysical.index (fst(s j)) i) t m /\
 LdOwnerRead.owner_flag (fst(s k)) (ExLoadAgIssue.slot (fst(s k)) b)=snd (LdOwnerOrigin.assigned (fst(s(S t))) m).
Proof.
 intros L N I R V Fin.
 assert (X:EdgeRetire.rob_valid (fst(s j)) i=1).
 { unfold LdEnable.valid in V. rewrite !andb_true_iff,Z.eqb_eq in V. exact (proj1 (proj1 V)). }
 destruct (PipelineExtend.extend _ _ _ _ _ L N I R X) as (e&u&K&B&E&Y&Z).
 pose proof (fun a A=>proj1 (Z a A)) as Eq.
 pose proof (selected _ _ _ _ k b K) as H. cbv zeta in H. rewrite Y in H.
 specialize (H E B). rewrite (Eq j ltac:(lia)) in H.
 destruct (H V (proj2 (PipelineLoadResidual.final s u j _ _ _ Eq) Fin)) as (t&m&A&D).
 pose proof (proj1 (proj1 A)) as T.
 assert (O1:WbRobGeneration.origin e u j (RobPhysical.index (fst(s j)) i) t m).
 { rewrite <- (Eq j ltac:(lia)) in A |- *.
   pose proof (DutEdge.previous _ _ _ _ K) as Lj.
   pose proof (StqFastTypeQNoA.plain _ _ _ _ Lj B) as Nj.
   pose proof (proj1 (NpcDeepTagUnited.maintained _ _ _ _ Lj Nj (FrontRetired.pending _ _ _ _ Lj Nj))) as G.
   destruct (RobHistory.event_source _ _ _ _ _ K E G i (Nat.le_refl i)) as [[|d] [[P [C U]] [B0 M]]].
   - pose proof (proj1 (C O ltac:(lia))) as R0.
     exfalso. clear -R0 K. destruct K as (x & ins & outs & rows & _ & _ & _ & _ & _ & Z0 & _).
     discriminate (Retire.unique _ _ _ _ _ R0 Z0).
   - assert (d=t) by exact (WbRobLatest.unique u j _ d t (conj P (conj B0 U)) (proj1 A)).
     subst d. exact (conj (conj P (conj C U)) (proj2 A)). }
 exists t,m. split.
 - destruct O1 as [[P [C U]] F]. split.
   + split;[exact P|]. split.
     * intros p H1. specialize (C p H1). rewrite (proj2 (Z p ltac:(lia))), !Eq in C by lia. exact C.
     * intros p H1. specialize (U p H1). rewrite Eq in U by lia. exact U.
   + unfold WbRobOwned.issued in F. rewrite Eq in F by lia. exact F.
 - rewrite !Eq in D by (pose proof (proj1 Fin);lia). exact D.
Qed.
End PipelineLoadGeneration.
