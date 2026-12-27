From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWalkNextIqArray.
Import MatchFtqBus WalkIq.
From Huma Require Import HumaDutWalkNextIqMask HumaDutStqPack.
From Huma Require Import HumaDutWalkNextIqRead HumaDutArbBus HumaDutLoadCore HumaDutStqWrite HumaDutWalkNextIqFlat.
Import ArbBus LoadLogic.
From Huma Require Import HumaDutNpcDeepJalIqFields HumaDutNpcDeepFormats HumaDutNpcNextDirect HumaDutStatusBits HumaDutNpcNextField
 HumaDutArb HumaDutArbGate HumaDutNpcDeepIqBranch HumaDutNpc HumaDutCsrIrq HumaDutExMulMask.
Import ReadZero NpcDeepJalIqFields.
From Huma Require Import HumaDutNpcDeepJalIqPins HumaDutWbRobMask.
Import NpcDeepJalIqPins.
From Huma Require Import HumaDutNpcDeepJalIqCircuit.
Import NpcDeepJalIqCircuit.
From Huma Require Import HumaDutWalkNextBareTrace HumaDutWalkNextBareGroup HumaDutMatchSource HumaDutMatchDiagField
 HumaDutWalkNextBarePhase HumaDutNpcDeepJalIqNop HumaDutMatchDiagLive HumaDutMatchFront
 HumaDutIqWordTrace HumaDutNpcDeepJalIqOrigin HumaDutWalkNextIqOrigin.
From Huma Require Import HumaDutIqWordGroup HumaDutNpcDeepJalIqFirst
 HumaDutNpcDeepJalIqHeld HumaDutNpcDeepJalIqAbsent HumaDutNpcDeepJalIqGroup
 HumaDutNpcDeepJalIqTrace HumaDutNpcDeepJalIqCode HumaDutNpcDeepJalIqInstr
 HumaDutWbRobRetained HumaDutFrontPacket HumaDutMatchDiagTrace.
From Huma Require Import HumaDutFrontLane HumaDutMatchRobPath HumaDutMatchReplay HumaDutMatchDecodeBus
 HumaDutMatchFtqRead HumaDutMatchFtqOrigin HumaDutFrontSweep HumaDutNpcDeepJalIbOrigin
 HumaDutNpcDeepJalIbQueue HumaDutNpcDeepJalIbSelected HumaDutNpcDeepJalIbEntry
 HumaDutNpcDeepJalIbUnique HumaDutMatchFtqEdge.
From Huma Require Import HumaDutNpcDeepJalIbAgeCover HumaDutPipelineRetired HumaDutNpcDeepJalIbAgeOrigin HumaDutStqFastTypeQBPack.
From Huma Require Import HumaDutRobTagTrace HumaDutGprOriginMatch HumaDutGprOrigin.
From Huma Require Import HumaDutNpcDeepJalIbAgeBound HumaDutNpcDeepJalIbAgeRestart HumaDutMatchPipeEdge
 HumaDutRobDoneEnqueue HumaDutMatchDecodeBus.
From Huma Require Import HumaDutRobDoneHistory HumaDutMatchRead.
From Huma Require Import HumaDutSharedIssue HumaDutPriority HumaDutGprOriginLink
 HumaDutRobDonePhysical HumaDutRobDonePort HumaDutRobDoneCursor.
From Huma Require Import HumaDutSequential.
From Huma Require Import HumaDutNpcDeepJalIbAgeStock HumaDutNpcDeepJalIbAgeGeneration HumaDutWbRobGeneration.
From Huma Require Import HumaDutNpcDeepJalRecControl.
From Huma Require Import HumaDutPipelineLast HumaDutNpcDeepJalRecAll HumaDutNpcDeepJalRecRank.
From Huma Require Import HumaDutNpcDeepJalRecClean HumaDutStqFastTypeQBCpControl
 HumaDutStqFastTypeQNoA HumaDutStqFastTypeQBUnited HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutPipelineActive HumaDutPipelineValid HumaDutStqFastTypeQBOrigin HumaDutGprOriginCommit.
Module FrontRetired.
Import MatchFront MatchDecodeBus MatchFtqRead NpcDeepJalIbOrigin NpcDeepJalIbQueue.
Definition tags s j i a m :=
 let z:=queued (cycle s a) m in
 (z<>cleared \/ StqFastTypeQBPack.lane (cycle s a) m=true) /\ snd (fst z)=ftq (cycle s j) i /\ snd z=lane (cycle s j) i.
Definition route env s j i :=
 exists a m h q,MatchRobPath.retired env s j i=Some (a,m) /\ tags s j i a m /\
 origin s a m=Some (h,q) /\ (0<h)%nat /\ intact s h j.
Lemma select init env s a m h q: DutTrace.legal init env s a -> (m<8)%nat ->
 origin s a m=Some (h,q) -> (queued (cycle s a) m<>cleared \/ StqFastTypeQBPack.lane (cycle s a) m=true) ->
 exists l,(h<=a)%nat /\ 0<=l<8 /\ NpcDeepJalIqHeld.valid (cycle s h) l /\
 MatchFtqEdge.writes (cycle s h) (word (cycle s h) 255825)=true /\
 queued (cycle s a) m=NpcDeepJalIbEntry.triple (cycle s h) l.
Proof.
 intros L M O N. destruct (recovered _ _ _ _ _ _ _ L M O) as (B&I&F).
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ h L B)) as [d H].
 assert (S0:exists l,NpcDeepJalIbSelected.selects (cycle s h) q l).
 { destruct N as [N|V].
   - apply (NpcDeepJalIbSelected.nonzero _ _ _ H I (NpcDeepJalIbUnique.onehot _ _ _ H I)).
     intro X. apply N. rewrite F. unfold send. unfold cycle in *. rewrite X. apply MatchDecodeBus.zero.
   - exact (PipelineValid.selected _ _ _ _ _ _ _ L M O V). }
 destruct S0 as [l D].
 destruct (NpcDeepJalIbSelected.selected _ _ _ _ H I D) as (R&V&W&C).
 exists l. exact (conj B (conj R (conj V (conj W (eq_trans F C))))).
Qed.
Theorem exact_word init env s j i: DutTrace.legal init env s j -> route env s j i ->
 MatchReplay.dispatched s j i=Sequential.fetch env s j i /\
 (forall h,MatchFtqOrigin.last_write s j (ftq (cycle s j) i) h ->
 NpcDeepJalIqHeld.valid (cycle s h) (lane (cycle s j) i)).
Proof.
 intros L (a&m&h&q&R&(N&Q&D)&O&P&U).
 destruct (MatchRobPath.bounds _ _ _ _ _ _ R) as [M A].
 destruct (select _ _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ a L ltac:(lia)) M O N)
   as (l&B&I&V&W&C).
 rewrite C in Q,D. change (word (cycle s h) 255825=ftq (cycle s j) i) in Q.
 change (l=lane (cycle s j) i) in D. subst l.
 assert (Known:FrontSweep.known s j (ftq (cycle s j) i)).
 { exists h. split;[lia|rewrite <- Q;exact W]. }
 assert (Only:forall b, MatchFtqOrigin.last_write s j (ftq (cycle s j) i) b -> b=h).
 { intros b (J&X&Z). rewrite <-Q in X,Z.
   destruct (Nat.lt_trichotomy b h) as [Y|[Y|Y]];auto.
   - specialize (Z h ltac:(lia)). unfold cycle,MatchReplay.at_cycle in *. congruence.
   - specialize (U b ltac:(lia)). unfold cycle,MatchReplay.at_cycle in *. congruence. }
 split;[|intros b Z;rewrite (Only b Z);exact V].
 destruct (FrontPacket.origin _ _ _ _ _ L Known) as (b&k&t&p&Path).
 pose proof (proj1 (proj2 (proj2 (proj2 Path)))) as Z.
 specialize (Only b Z). subst b.
 pose proof (proj1 (FrontLane.packet _ _ _ _ _ _ _ _ _ _ L I Path)) as X.
 destruct Path as (_&_&_&_&_&Sent&_).
 rewrite (MatchRobPath.exact_word _ _ _ _ _ L),R. unfold Sequential.fetch.
 cbn [MatchRobPath.read]. unfold MatchSource.group,MatchSource.provenance_at.
 rewrite Sent. change (fst (fst (queued (cycle s a) m))=
   MatchSource.instruction (word (cycle s k) 177195) (lane (cycle s j) i)).
 rewrite C. exact X.
Qed.
Theorem reduce init env s j i: DutTrace.legal init env s j -> route env s j i ->
 MatchRobPath.agreement env s j i /\
 (forall h,MatchFtqOrigin.last_write s j (ftq (cycle s j) i) h ->
 NpcDeepJalIqHeld.valid (cycle s h) (lane (cycle s j) i)).
Proof.
 intros L P. destruct (exact_word _ _ _ _ _ L P) as [E V].
 split;[|exact V]. intros _. rewrite (MatchRobPath.exact_word _ _ _ _ _ L) in E. exact E.
Qed.
Theorem initialized init env s j i : DutTrace.legal init env s j -> route env s j i ->
 FrontPacket.initialized env s j (ftq (cycle s j) i).
Proof.
 intros L (a&m&h&q&R&(N&Q&D)&O&P&U).
 destruct (MatchRobPath.bounds _ _ _ _ _ _ R) as [M A].
 destruct (select _ _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ a L ltac:(lia)) M O N)
   as (l&B&I&V&W&C).
 rewrite C in Q. change (word (cycle s h) 255825=ftq (cycle s j) i) in Q.
 right;left. exists h. split;[lia|rewrite <-Q;exact W].
Qed.
Definition queued_path env s j i :=
 exists a m,MatchRobPath.retired env s j i=Some (a,m) /\ tags s j i a m /\
 forall v,(a<v<j)%nat ->
   MatchFtqEdge.writes (cycle s v) (ftq (cycle s j) i)=false.
Definition physical env s j i :=
 (0<j /\ i<8)%nat /\ GprOriginMatch.insn (GprOrigin.source s j i)<>0 /\
 forall a m,MatchRobPath.retired env s j i=Some (a,m) ->
 forall v,(a<v<j)%nat -> MatchFtqEdge.writes (cycle s v) (ftq (cycle s j) i)=false.
Definition balance env s j i :=
 (0<j /\ i<8)%nat /\ GprOriginMatch.insn (GprOrigin.source s j i)<>0 /\
 forall a m t,MatchRobPath.retired env s j i=Some (a,m) ->
 (S t<j)%nat -> RobEnqueue.active (cycle s (S t)) m ->
 MatchPipeEdge.rename_time env s (S t)=Some a ->
 (RobHistory.sourced env s j (Z.to_nat (MatchRead.robid (cycle s j) i)) \/
  forall v,(S t<=v<j)%nat -> flag (cycle s v) 89879=false) /\
 NpcDeepJalIbAgeBound.stable env s j t m.
Definition window env s j i :=
 forall a m t,MatchRobPath.retired env s j i=Some (a,m) ->
 WbRobGeneration.origin env s j (Z.to_nat (MatchRead.robid (cycle s j) i)) t m ->
 MatchPipeEdge.rename_time env s (S t)=Some a ->
 NpcDeepJalIbAgeStock.stable env s j t m.
Definition stock env s j i :=
 forall a m t,MatchRobPath.retired env s j i=Some (a,m) ->
 WbRobGeneration.origin env s j (Z.to_nat (MatchRead.robid (cycle s j) i)) t m ->
 MatchPipeEdge.rename_time env s (S t)=Some a ->
 NpcDeepJalRecControl.stable env s j t m.
Theorem ends init env s k : DutTrace.legal init env s k -> NpcDeepJalRecRank.valid env s k.
Proof.
 intros L t m a h q K R E A I F.
 exact (PipelineLast.appended init env s t m a h q
   (WbRobRetained.prefix _ _ _ _ (S(S t)) L K) R E A I F).
Qed.
Theorem pending init env s j : DutTrace.legal init env s j ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j.
Proof.
 intros L N. exact (StqFastTypeQBCpControl.reduce _ _ _ _ L N
   (NpcDeepJalRecClean.reduce _ _ _ _ L N (ends _ _ _ _ L))).
Qed.
Theorem history init env s j : DutTrace.legal init env s j ->
 StqFastTypeQNoA.rv32im s j -> SharedIssue.history env s j.
Proof.
 intros L A. pose proof (StqFastTypeQNoA.plain _ _ _ _ L A) as N.
 exact (conj A (or_introl (or_intror (NpcDeepJalRecClean.reduce _ _ _ _ L N (ends _ _ _ _ L))))).
Qed.
Lemma recovered init env s j i :
 DutTrace.legal init env s j -> SharedIssue.history env s j ->
 window env s j i.
Proof.
 intros L H a m t R O A.
 exact (NpcDeepJalRecControl.reduce _ _ _ _ _ _ _ L (SharedIssue.derive _ _ _ _ L H) O
   (NpcDeepJalRecAll.stable _ _ _ _ _ _ _ L (SharedIssue.derive _ _ _ _ L H) (ends _ _ _ _ L) O)).
Qed.
Definition counted env s j i :=
 (0<j /\ i<8)%nat /\ GprOriginMatch.insn (GprOrigin.source s j i)<>0 /\
 RobHistory.sourced env s j (Z.to_nat (MatchRead.robid (cycle s j) i)) /\ window env s j i.
Theorem event init env s j :
 DutTrace.legal init env s (S j) ->
 let i:=Slots.slot (env (S j)) in
 Priority.event (env j) (env (S j)) (cycle s j) i ->
 GprOriginMatch.insn (GprOrigin.source s j i)<>0 ->
 SharedIssue.recovery env s j -> window env s j i -> counted env s j i.
Proof.
 intros L i E N R W. pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I. fold i in I.
 pose proof (RobHistory.event_source _ _ _ _ _ L E (SharedIssue.redirects _ _ _ _ P R) i ltac:(lia)) as S0.
 destruct j as [|j];[destruct S0 as (a&[B _]&_);lia|].
 assert (NZ:GprOrigin.source s (S j) i<>0).
 { intro Z. apply N. rewrite Z. reflexivity. }
 assert (Q:Z.to_nat (MatchRead.robid (cycle s (S j)) i)=RobPhysical.index (cycle s (S j)) i).
 { unfold cycle. rewrite (GprOriginLink.row_id _ _ _ _ _ P I),
     (GprOriginLink.retained _ _ _ _ (RobPhysical.index (fst (s (S j))) i) P
       (proj1 (RobPort.coordinates _ _ (RobCursor.on_trace _ _ _ _ P) I)) NZ).
   exact (Nat2Z.id _). }
 split;[split;[lia|exact I]|]. split;[exact N|].
 split;[rewrite Q;exact S0|exact W].
Qed.
Theorem bounded init env s j i: DutTrace.legal init env s j -> balance env s j i -> route env s j i.
Proof.
 intros L ((J&I)&N&U). destruct j as [|j];[lia|].
 destruct (RobTagTrace.nonempty _ _ _ _ _ L I N) as (a&m&R&Y0&Y1).
 pose proof (conj (or_introl (B:=StqFastTypeQBPack.lane (cycle s a) m=true) Y0) Y1) as T.
 destruct (PipelineRetired.held_source _ _ _ _ _ _ _ L R) as (t&Jt&E&X&Powered&Last).
 destruct (U a m t R Jt E X) as [Z0 G].
 assert (B:forall v,(S t<=v<S j)%nat -> flag (cycle s v) 89879=false).
 { destruct Z0 as [Z0|Z0];[exact (PipelineRetired.quiet _ _ _ _ _ Last Z0)|exact Z0]. }
 assert (W:forall v,(S t<=v<S j)%nat -> powered (env v)=true /\ flag (cycle s v) 89879=false)
 by (intros v D;exact (conj (Powered v D) (B v D))).
 pose proof (NpcDeepJalIbAgeBound.protect _ _ _ _ t m L ltac:(lia) E W G) as H.
 pose proof (NpcDeepJalIbAgeRestart.protect _ _ _ _ t m L ltac:(lia) E W H) as F.
 pose proof (NpcDeepJalIbAgeCover.protect _ _ _ _ t m L ltac:(lia) E W F) as A.
 destruct (NpcDeepJalIbAgeOrigin.available _ _ _ _ _ _
   (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) E X) as (h&q&O&[P _]&_).
 exists a,m,h,q. exact (conj R (conj T (conj O (conj P (A a h q X O))))).
Qed.
Theorem protected init env s j i : DutTrace.legal init env s j -> counted env s j i -> route env s j i.
Proof.
 intros L ((J&I)&N&Src&U). destruct j as [|j];[lia|].
 destruct (RobTagTrace.nonempty _ _ _ _ _ L I N) as (a&m&R&Y0&Y1).
 pose proof (conj (or_introl (B:=StqFastTypeQBPack.lane (cycle s a) m=true) Y0) Y1) as T.
 destruct (PipelineRetired.generation _ _ _ _ _ _ _ L R Src) as (t&G&X).
 pose proof (proj1 (proj1 G)) as Jt.
 pose proof (NpcDeepJalIbAgeGeneration.running _ _ _ _ _ (proj1 G) (S t) ltac:(lia)) as D.
 pose proof (NpcDeepJalIbAgeStock.reduce _ _ _ _ t m L Jt (proj1 (proj2 G)) D (U a m t R G X)) as Z0.
 pose proof (NpcDeepJalIbAgeGeneration.intact _ _ _ _ _ _ _ L G Z0) as A.
 destruct (NpcDeepJalIbAgeOrigin.available _ _ _ t m a
   (WbRobRetained.prefix _ _ _ _ (S t) L (Nat.lt_le_incl _ _ (proj1 (proj1 G)))) (proj1 (proj2 G)) X)
   as (h&q&O&[P _]&_).
 exists a,m,h,q. exact (conj R (conj T (conj O (conj P (A a h q X O))))).
Qed.
Definition plain env s j i := queued_path env s j i \/ physical env s j i.
Definition buffered env s j i := plain env s j i \/ balance env s j i \/ counted env s j i.
Lemma queued_of_rob init env s j i : DutTrace.legal init env s j ->
 plain env s j i -> queued_path env s j i.
Proof.
 intros L [A|((J&I)&N&U)];[exact A|].
 destruct j as [|j];[lia|].
 destruct (RobTagTrace.nonempty _ _ _ _ _ L I N) as (a&m&R&Y0&Y1).
 pose proof (conj (or_introl (B:=StqFastTypeQBPack.lane (cycle s a) m=true) Y0) Y1) as T.
 exists a,m. exact (conj R (conj T (U _ _ R))).
Qed.
Theorem locate init env s j i: DutTrace.legal init env s j -> buffered env s j i -> route env s j i.
Proof.
 intros L [B0|[B0|B0]];[|exact (bounded _ _ _ _ _ L B0)|exact (protected _ _ _ _ _ L B0)]. destruct (queued_of_rob _ _ _ _ _ L B0) as (a&m&R&T&U).
 destruct (MatchRobPath.bounds _ _ _ _ _ _ R) as [M A].
 pose proof (proj1 (PipelineRetired.active _ _ _ _ _ _ _ L R)) as P.
 destruct (PipelineRetired.source _ _ _ _ _ _ _ L R) as (t&Jt&E&X).
 pose proof (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) as Lt.
 destruct (NpcDeepJalIbAgeOrigin.available _ _ _ _ _ _ Lt E X)
   as (h&q&O&[B _]&_).
 exists a,m,h,q. split;[exact R|]. split;[exact T|]. split;[exact O|]. split;[exact B|].
 pose proof (WbRobRetained.prefix _ _ _ _ a L ltac:(lia)) as LA.
 destruct T as (N&Q&_).
 destruct (select _ _ _ _ _ _ _ LA M O N) as (l&_&_&_&_&C).
 rewrite C in Q. change (word (cycle s h) 255825=ftq (cycle s j) i) in Q.
 intros v J. destruct (Nat.lt_ge_cases v (S a)) as [Early|Late].
 - destruct (NpcDeepJalIbAgeCover.through_decode _ _ _ _ _ _ _ _ Lt E X O)
     as [(_&_&_&_&Safe) _]. exact (Safe v ltac:(lia)).
 - rewrite Q. apply U. lia.
Qed.
Definition matching env s j i := MatchRobPath.agreement env s j i \/ buffered env s j i.
Theorem agreement init env s j i : DutTrace.legal init env s j ->
 matching env s j i -> MatchRobPath.agreement env s j i.
Proof. intros L [M|M];[exact M|exact (proj1 (reduce _ _ _ _ _ L (locate _ _ _ _ _ L M)))]. Qed.
Theorem dispatched init env s j i : DutTrace.legal init env s j -> buffered env s j i ->
 MatchReplay.dispatched s j i=Sequential.fetch env s j i.
Proof. intros L B. exact (proj1 (exact_word _ _ _ _ _ L (locate _ _ _ _ _ L B))). Qed.
Theorem issue_word init env s j :
 DutTrace.legal init env s (S j) ->
 let i:=Slots.slot (env (S j)) in
 Priority.event (env j) (env (S j)) (cycle s j) i ->
 GprOriginMatch.insn (GprOrigin.source s j i)<>0 ->
 SharedIssue.recovery env s j -> window env s j i ->
 GprOriginMatch.insn (GprOrigin.source s j i)=Sequential.fetch env s j i.
Proof.
 intros L i E N H W. pose proof (event _ _ _ _ L E N H W) as B.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (dispatched _ _ _ _ i P (or_intror (or_intror B))) as D.
 destruct j as [|j];[pose proof (proj1 B);lia|].
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I. fold i in I.
 rewrite (GprOriginLink.same_packet _ _ _ _ _ P I) in D;[exact D|].
 intro X. apply N. rewrite X. reflexivity.
Qed.
Theorem active init env s j :
 DutTrace.legal init env s (S j) ->
 let i:=Slots.slot (env (S j)) in
 Priority.event (env j) (env (S j)) (cycle s j) i ->
 SharedIssue.history env s j -> route env s j i.
Proof.
 intros L i E H. pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I. fold i in I.
 pose proof (RobHistory.event_source _ _ _ _ _ L E (SharedIssue.redirects _ _ _ _ P (or_intror H)) i ltac:(lia)) as S0.
 destruct j as [|j];[destruct S0 as (a&[B _]&_);lia|].
 assert (Q:Z.to_nat (MatchRead.robid (cycle s (S j)) i)=RobPhysical.index (cycle s (S j)) i).
 { unfold cycle. rewrite (GprOriginLink.row_id _ _ _ _ _ P I),
     (GprOriginCommit.occupied _ _ _ _ (RobPhysical.index (fst (s (S j))) i) P
       (proj1 (RobPort.coordinates _ _ (RobCursor.on_trace _ _ _ _ P) I)) S0).
   exact (Nat2Z.id _). }
 change (RobHistory.sourced env s (S j) (RobPhysical.index (cycle s (S j)) i)) in S0.
 rewrite <-Q in S0.
 destruct (WbRobGeneration.source _ _ _ _ _ P S0) as (t&m&G).
 pose proof (proj1 (proj1 G)) as Jt.
 pose proof (WbRobRetained.prefix _ _ _ _ (S t) P ltac:(lia)) as Lt.
 destruct (StqFastTypeQBOrigin.dispatch _ _ _ _ _ Lt ltac:(lia) (proj1 (proj2 G))) as (a&X&_&_&_&_&_&V).
 pose proof (PipelineActive.replay _ _ _ _ i _ _ _ P G X) as R.
 pose proof (RobTagTrace.tags _ _ _ _ _ _ _ P I Q R) as T.
 pose proof (recovered _ _ _ _ i P H) as U.
 pose proof (NpcDeepJalIbAgeGeneration.running _ _ _ _ _ (proj1 G) (S t) ltac:(lia)) as D.
 pose proof (NpcDeepJalIbAgeStock.reduce _ _ _ _ t m P Jt (proj1 (proj2 G)) D (U a m t R G X)) as Z0.
 pose proof (NpcDeepJalIbAgeGeneration.intact _ _ _ _ _ _ _ P G Z0) as A.
 destruct (NpcDeepJalIbAgeOrigin.available _ _ _ t m a Lt (proj1 (proj2 G)) X) as (h&q&O&[B _]&_).
 exists a,m,h,q. exact (conj R (conj (conj (or_intror V) T) (conj O (conj B (A a h q X O))))).
Qed.
End FrontRetired.
