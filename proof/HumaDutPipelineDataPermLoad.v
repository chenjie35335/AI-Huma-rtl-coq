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

From Huma Require Import HumaDutStqFastTypeStore HumaDutExLoadAgHistory HumaDutExLoadAgIssue HumaDutExLoadLast
 HumaDutExLoadRetire HumaDutPipelineLoadPaHistory HumaDutWbRobRetained HumaDutStqFastTypeQPlain
 HumaDutPipelineLoadAgOwner HumaDutPipelineLoadAgStay HumaDutRobDonePhysical HumaDutRobDonePort
 HumaDutGprOriginLink HumaDutWbRobNonzero HumaDutPipelineLoadReturned HumaDutPipelineLoadPf
 HumaDutPipelineDelivery HumaDutNpcDeepLoadTlbLane HumaDutNpcDeepLoadTlbOwner
 HumaDutNpcDeepLoadTlbPriority HumaDutPipelineLoadPaWire HumaDutPipelineLoadPfFinal
 HumaDutLdEnable HumaDutPipelineLoadPaStep.
From Huma Require Import HumaDutWbRobGeneration HumaDutPipelineDataIndices HumaDutNpcDeepStaTlbLast HumaDutPipelineDataBypassConsumed HumaDutPtwNextDrob
 HumaDutNpcDeepStaTlbRoute HumaDutNpcDeepStaTlbPins HumaDutNpcDeepStaTlbOwner HumaDutNpcDeepLoadTlbChannel HumaDutReadZero HumaDutPtwNextDport HumaDutMatchPath.
Module PipelineDataPermLoad.
Lemma last_write init env s j i k u (L:DutTrace.legal init env s j) (I:(i<8)%nat)
 (K:(k<j)%nat) (U:(u<4)%nat) (V:NpcDeepLoadTlbLane.valid (fst(s k)) (NpcDeepLoadTlbLane.path_at u))
 (D:NpcDeepLoadTlbOwner.unique s j i k u):
 NpcDeepStaTlbLast.last s j (PtwDrob.robno (fst(s j)) i) k (PipelineDataIndices.port u).
Proof.
 destruct D as [A [B C]].
 assert (X:PipelineDataIndices.port u=ReadZero.id (PtwDport.result (NpcDeepLoadTlbChannel.channel u))).
 { clear - U. do 4 (destruct u;[reflexivity|]);lia. }
 rewrite X.
 pose proof (proj1 (PtwDrob.on_trace _ _ _ _ _ L I)) as Q.
 pose proof (MatchPath.earlier _ _ _ _ k L ltac:(lia)) as T. split.
 - rewrite (NpcDeepStaTlbRoute.selected_at _ _ _ _ _ T Q). refine (NpcDeepLoadTlbOwner.dispatch _ _ _ U _ B).
   destruct (Frame.at_edge _ _ _ _ T) as [d H].
   unfold NpcDeepStaTlbRoute.fire. rewrite (NpcDeepLoadTlbOwner.active _ _ _ H U V),A,Z.eqb_refl. reflexivity.
 - intros t R. rewrite (NpcDeepStaTlbRoute.selected_at _ _ _ _ _ (MatchPath.earlier _ _ _ _ t L ltac:(lia)) Q).
   rewrite <- (app_nil_r NpcDeepStaTlbPins.lanes), (NpcDeepStaTlbOwner.skip _ _ _ [] (C t R)). reflexivity.
Qed.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis Tr:LdEnable.trap old=false.
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.

Let n:=RobPhysical.index old i.
Lemma source k b: ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in
 ExLoadRetire.robno old i=Z.of_nat n /\
 exists h m a, ExLoadAgHistory.paired s k q (S h) a /\
 WbRobNonzero.allocated_lane s j n h m.
Proof.
 intros Fin q.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (RobPhysical.event _ _ _ _ _ L E) as (B & V & _).
 pose proof (proj1 (RobPort.coordinates _ _ V B)) as J. fold i old n in J.
 pose proof (StqFastTypeStore.load_opcode _ K) as O.
 assert (NZ:GprOrigin.source s j i<>0) by (intro Z;unfold x in O;rewrite Z in O;discriminate).
 assert (Tag:ExLoadRetire.robno old i=Z.of_nat n).
 { destruct j;[contradiction|]. exact (eq_trans (GprOriginLink.row_id _ _ _ _ _ P B)
     (GprOriginLink.retained _ _ _ _ n P J NZ)). }
 rewrite Tag in Fin. destruct Fin as [T [W U]].
 pose proof (WbRobRetained.prefix _ _ _ _ (S k) P ltac:(lia)) as Lk.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as NA.
 assert (NK:StqFastTypeQPlain.no_atomic s (S k)) by (intros t l H;apply NA;lia).
 destruct (PipelineLoadAgOwner.writer _ _ _ _ _ _ Lk NK W) as (h&m&a&l&Pa&Alloc&D).
 assert (A:WbRobNonzero.allocated_lane s j n h m).
 { destruct Alloc as [[T0 [Y No]] M]. split;[|exact M]. split;[lia|]. split;[exact Y|].
   intros u R. destruct (le_lt_dec (S k) u) as [Gt|Lt];[|apply No;lia].
   destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ u P ltac:(lia))) as [d H].
   exact (PipelineLoadAgStay.kept _ _ _ H J (U u ltac:(lia))). }
 exact (conj Tag (ex_intro _ h (ex_intro _ m (ex_intro _ a (conj Pa A))))).
Qed.
Theorem origin: exists t m k u, WbRobGeneration.origin env s j n t m /\
 (S t<k<j)%nat /\ (u<4)%nat /\ PipelineDataBypassConsumed.valid (fst(s k)) u /\
 NpcDeepStaTlbLast.last s j (PtwDrob.robno old i) k (PipelineDataIndices.port u).
Proof.
 destruct (PipelineLoadPfFinal.by_opcode _ _ _ _ L E N Tr (StqFastTypeStore.load_opcode _ K)) as (k&b&Fin).
 destruct (source k b Fin) as (Tag&h&m&a&Pa&A).
 set (q:=ExLoadAgIssue.slot (fst(s k)) b) in *.
 fold i old n in Tag,A. fold old i in Fin.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as NA.
 pose proof (proj1 Fin) as T.
 pose proof (PipelineLoadPf.by_opcode _ _ _ _ k b L E N Tr (StqFastTypeStore.load_opcode _ K) Fin) as NoPf.
 pose proof (PipelineLoadReturned.valid init env s k _ b (WbRobRetained.prefix _ _ _ _ (S k) P ltac:(lia))
     ltac:(intros u m0 T0;apply NA;lia) (proj1 (bitSlice_bounds 27 34 _)) (proj1 (proj2 Fin)) NoPf) as Valid.
 pose proof (WbRobRetained.prefix _ _ _ _ k P ltac:(lia)) as Pk.
 destruct (ExLoadAgIssue.owner _ _ _ _ _ _ Pk (proj1(proj2 Fin))) as [Q X].
 fold q in Q,X,Valid. rewrite Tag in X.
 destruct (PipelineLoadPaHistory.history _ _ _ _ _ _ _ Pk Q Pa) as [[Empty _]|[p [Last _]]].
 { unfold PipelineLoadPaStep.result in Empty. rewrite Valid in Empty. discriminate. }
 pose proof (PipelineDelivery.resident _ _ _ _ i h m L E N A) as C.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as Slot. fold i in Slot.
 assert (Range:(0<p<j)%nat) by (destruct Pa as (_&Time&_);destruct Last as [Z _];lia).
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ p L ltac:(lia))) as [d H].
 destruct (PipelineLoadPaWire.at_port _ _ _ H Q (proj1 (proj2 Last))) as (l&W&V&_).
 destruct (proj1 W) as [Y Z].
 set (u:=(l-14)%nat).
 assert (U:(u<4)%nat) by (unfold u;lia).
 assert (Id:l=NpcDeepLoadTlbLane.path_at u) by (unfold NpcDeepLoadTlbLane.path_at,u;lia).
 rewrite Id in W,V.
 pose proof (NpcDeepLoadTlbPriority.unique init env s j k q h m n a p i u P NA ltac:(lia) Q Pa X A C Tag Last U W V) as Unique.
 exists h,m,p,u. split;[exact (conj C (proj2 A))|].
 split;[destruct Pa as (_&Time&_);destruct Last as [R _];lia|].
 split;[exact U|]. split.
 - unfold PipelineDataBypassConsumed.valid. rewrite (proj2 (Nat.ltb_lt _ _) U). exact V.
 - exact (last_write _ _ _ _ _ _ _ P Slot (proj2 Range) U V Unique).
Qed.
End Report.
End PipelineDataPermLoad.
