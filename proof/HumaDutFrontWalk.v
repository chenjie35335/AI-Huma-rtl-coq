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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutLoadFetch HumaDutEdgeRetire.
From Huma Require Import HumaDutLoadCore HumaDutFetchLine HumaDutRobFlags HumaDutMemoryValid
  HumaDutCsrIrq HumaDutWalkBank2 HumaDutPriority HumaDutPc.
From Huma Require Import HumaDutFetchValid HumaDutWalkBank0 HumaDutWalkBank1.
From Huma Require Import HumaDutWalkNext.
Import WalkNext.
From Huma Require Import HumaDutWalkNextGate HumaDutWalkNextRef HumaDutWalkNextMode
  HumaDutPtwNextInputs HumaDutPtwNextGate HumaDutPtwNextEdge HumaDutPtwNextObserved
  HumaDutPtwNextAligned HumaDutPtwNextTags HumaDutPtwNextKeep HumaDutPtwNextValid.
From Huma Require HumaWalkChecker.
Import WalkGate WalkRef WalkNext LoadLogic PtwInputs PtwEdge PtwObserved PtwAligned PtwTags PtwKeep.
From Huma Require Import HumaDutWalkNextPa HumaDutPtwNextQuery HumaDutPtwNextPair HumaDutStqWrite.
Import PtwQuery.
From Huma Require Import HumaDutPtwNextRecords HumaDutPtwNextBypass HumaDutPtwNextDirect
  HumaDutWalkNextIqOrigin HumaDutWalkNextIqPte HumaDutWalkNextIqLookup HumaDutWalkNextIqSaved
  HumaDutMatchFtqOrigin HumaDutMatchFtqRead HumaDutMatchFront.
From Huma Require Import HumaDutPtwNextRetire.
From Huma Require Import HumaDutPtwNextPage HumaDutWalkNextBareFtq
  HumaDutWalkNextBareTrace HumaDutWalkNextBareGroup HumaDutPtwNextItlb HumaDutMatchDiagTrace HumaDutMatchDiagJoint HumaDutMatchDiagField.
From Huma Require Import HumaDutPtwNextLookup HumaDutPtwNextLookupValid HumaDutPtwNextDelivered
  HumaDutWalkNextBare HumaDutWalkNextBareIdle.
From Huma Require Import HumaDutPtwNextLookupAccess HumaDutPtwNextAccess HumaDutPtwNextTranslated
  HumaDutPtwNextRecent HumaDutPtwNextCanonical HumaDutPtwNextLookupRecords HumaDutPtwNextSelect
  HumaDutStq HumaDutReadRoute HumaDutReadTree.
From Huma Require Import HumaDutPtwNextIwalk HumaDutPtwNextRefResult HumaDutPtwNextPhysical.
From Huma Require Import HumaDutPtwNextRefRecords HumaDutPtwNextLineHistory HumaDutModeTrace.
From Huma Require Import HumaDutPtwNextDrobHistory HumaDutPtwNextDport HumaDutPtwNextLineRecords
  HumaDutExLoadMux HumaDutReadZero HumaDutLoadDecode HumaDutPtwNextLanes HumaDutPtwNextAccess.
From Huma Require Import HumaDutPtwNextDCache HumaDutPtwNextDCacheRows HumaDutPtwNextDWrite
 HumaDutPtwNextDLayout HumaDutPtwNextDrecords.
From Huma Require Import HumaDutPtwNextDCached HumaDutPtwNextDFlow HumaDutPtwNextDPaths
 HumaDutPtwNext HumaDutPtwNextDArray.
From Huma Require Import HumaDutFrontOrigin HumaDutFrontSweep HumaDutFrontIq HumaDutWalkNextIqRoute
 HumaDutPtwNextDReady HumaDutPtwNextDrecords.
From Huma Require Import HumaDutFrontBalance HumaDutPtabFlow HumaDutPtabBound HumaDutPtabCount
 HumaDutFrontFlow HumaDutFrontCount HumaDutIqCount.
From Huma Require Import HumaDutFrontPacket HumaDutSequential HumaDutMatchSource HumaDutIqWordTrace HumaDutIqWordGroup HumaDutFrontContext HumaDutFrontRetirePc HumaDutRankAligned HumaDutNpcDeepJalFifoBase.
From Huma Require Import HumaDutFrontLane HumaDutNpcDeepJalIqHeld.
Module FrontWalk.
Import PtwAccess.
Section Run.
Variables (start:State) (env:nat->State) (snaps:nat->IFF) (j:nat).
Let s:=fun n=>fst (snaps n).
Let i:=Slots.slot (env (S j)).
Definition written := FrontPacket.initialized env snaps j (MatchFtqRead.ftq (s j) i).
Definition queues t :=
 exists a k p, PtwRetire.chain env snaps j a k t /\
   (t<k<=a)%nat /\ (a<j)%nat /\ (0<p)%nat /\ PtabFlow.source snaps k=Some p /\
   word (s t) 160128=NpcDeepJalFifoBase.fetch (s k) /\
   PtabCount.take (s k)=true /\ IqCount.take (s k)=true /\
   IqCount.size (s k)<=15 /\ PtabCount.size (s k)<=15 /\ FrontCount.size (s k)<=8.
Definition nop_valid t := Sequential.fetch env snaps j i=19 ->
 FrontRetirePc.active env snaps j t \/
 forall h,MatchFtqOrigin.last_write snaps j (MatchFtqRead.ftq (s j) i) h ->
   NpcDeepJalIqHeld.valid (s h) (MatchFtqRead.lane (s j) i).
Definition issued :=
 match MatchSource.provenance_at env snaps j i with
 | MatchFront.Sent k=>s k
 | MatchFront.Prior _=>s j
 end.
Definition lookup t u :=
 WalkIqRoute.route env snaps j i t /\ queues t /\
 FrontContext.context issued=FrontContext.context (s u) /\
 (nop_valid t -> WalkIqRoute.source_ok env snaps j t) /\ PtwRetire.latest snaps t u /\
 ((0<u<=t)%nat /\ (t<j)%nat) /\ flag (s u) 160114=true /\
 PtwRecords.fetch_link (WalkNext.fetch (s j) i) (word (s u) 329497).
Hypothesis L:DutTrace.legal start env snaps (S j).
Theorem reached : written -> exists t u, lookup t u.
Proof.
 intro W. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Stq.on_trace _ _ _ _ P) as [d0 [H0 U0]].
 pose proof (FrontPacket.known _ _ _ _ _ P
   (proj1 (MatchFtqRead.read _ _ _ H0 U0 (proj1 (Slots.on_trace _ _ _ _ L)))) W) as A.
 destruct (FrontPacket.origin _ _ _ _ _ P A) as (a&k&t&p0&Path).
 pose proof (RankAligned.pc _ _ _ _ _ _ _ _ _ P Path) as Pc.
 pose proof (FrontRetirePc.address _ _ _ _ i _ _ _ _ P (proj1 (Slots.on_trace _ _ _ _ L)) Path) as Eq.
 pose proof Path as Path0. destruct Path as (T&K&B0&F&Z&Sent&Y&W0).
 assert (C:MatchFront.source env snaps a=Some k) by (unfold MatchFront.source;rewrite Z;reflexivity).
 assert (R:WalkIqRoute.route env snaps j i t) by (exists a,k;exact (conj F (conj C Y))).
 pose proof (proj1 (WalkIqRoute.fields _ _ _ _ _ _ P R)) as J.
 destruct (WalkIqLookup.from_iq _ _ _ _ _ (WalkOrigin.prefix _ _ _ _ k P ltac:(lia)) (proj1 T) Y)
   as (u&U&I&V&D&_).
 assert (N:PtwRetire.latest snaps t u) by exact (conj U (conj I D)).
 assert (Q:PtwRetire.chain env snaps j a k t) by exact (conj F (conj C (conj Y (proj1 T)))).
 exists t,u. split;[exists a,k;exact (conj F (conj C Y))|].
 split.
 - pose proof (WalkOrigin.prefix _ _ _ _ k P ltac:(lia)) as G.
   destruct k as [|k];[lia|]. destruct (Frame.at_edge _ _ _ _ G) as [d H].
   pose proof (FrontIq.taken _ _ H (FrontIq.issued _ _ _ _ Z)) as Take.
   exists a,(S k),p0. split;[exact Q|]. split;[lia|]. split;[lia|].
   split;[exact B0|]. split;[exact W0|]. split;[exact Pc|]. split;[rewrite (PtabFlow.synchronized d (s (S k)) H);exact Take|].
   split;[exact Take|]. split;[exact (proj2 (FrontBalance.capacity _ _ _ _ G))|].
   exact (conj (PtabBound.capacity _ _ _ _ G) (proj2 (FrontFlow.capacity _ _ _ _ G))).
 - split.
   { unfold issued,MatchSource.provenance_at. change (MatchSource.trace env snaps j (MatchFtqRead.ftq (MatchFront.cycle snaps j) i)=MatchFront.Sent k) in Sent. rewrite Sent.
     exact (FrontContext.lookup _ _ _ _ _ _ _ _ _ _ P Path0 N). }
   split.
   { intro Nop. split;[|exact Eq].
     pose proof (proj1 (proj2 (MatchFtqRead.read _ _ _ H0 U0 (proj1 (Slots.on_trace _ _ _ _ L))))) as Lane.
     destruct (Z.eq_dec (Sequential.fetch env snaps j i) 19) as [Same|Diff].
     { destruct (Nop Same) as [Active|Valid];[exact Active|].
       exact (proj2 (FrontLane.packet _ _ _ _ _ _ _ _ _ _ P Lane Path0) (Valid a F)). }
     destruct (Frame.at_edge _ _ _ _ (WalkOrigin.prefix _ _ _ _ t P ltac:(lia))) as [e G].
     apply (IqWordGroup.live e (s t) G _ Lane).
     unfold Sequential.fetch,MatchSource.group,MatchSource.provenance_at in Diff.
     fold (s j) in Diff. fold i in Lane.
     change (0<=MatchFtqRead.lane (s j) i<8) in Lane.
     change (MatchSource.trace env snaps j (MatchFtqRead.ftq (MatchFront.cycle snaps j) i)=MatchFront.Sent k) in Sent. rewrite Sent in Diff. cbn [MatchFront.decode] in Diff.
     rewrite (IqWordTrace.read _ _ _ _ _ _ (WalkOrigin.prefix _ _ _ _ k P ltac:(lia)) Y Lane),
       (IqWordGroup.word_at e (MatchFront.cycle snaps t) G _ Lane) in Diff. exact Diff. }
   split;[exact N|]. split;[exact (conj U J)|].
 exact (proj2 (PtwRetire.routed _ _ _ _ L _ _ _ _ Q N)).
Qed.
Lemma bypass_at u : FrontContext.context issued=FrontContext.context (s u) ->
 WalkBare.bypass issued -> WalkBare.bypass (s u).
Proof.
 unfold FrontContext.context. intros E. injection E as Sat Mode.
 unfold WalkBare.bypass,WalkBare.satp. cbn [pick key offset]. rewrite Sat,Mode. auto.
Qed.
Definition direct := written /\ WalkBare.bypass issued /\ forall t u,lookup t u -> nop_valid t.
Theorem bypass : direct -> WalkIqRoute.history env snaps j.
Proof.
 intros [W [A F]]. destruct (reached W) as (t&u&P).
 pose proof (F _ _ P) as B.
 destruct P as (R&_&Ctx&D&(U&V&J)&_).
 exists t. split;[exact R|]. split;[lia|]. split;[|exact (D B)].
 intros m K Y M. destruct (Nat.lt_trichotomy u m) as [X|[X|X]].
 - change (flag (fst (snaps m)) 158920=true) in Y. rewrite (J m ltac:(lia)) in Y. discriminate.
 - subst m. exact (bypass_at _ Ctx A).
 - pose proof (M u ltac:(lia)) as E. change (flag (fst (snaps u)) 158920=false) in E. congruence.
Qed.
Definition translation u :=
 if PtwLineRecords.enabled (s j) then
   exists m v, word issued 235493=PA.mode_code m /\ PtwLineRecords.source env snaps u v /\
     PtwLineRecords.tags (s j) i (s v) /\ word (s j) 235493=PA.mode_code m /\
     PtwRefRecords.representable (s v) m
 else WalkBare.bypass issued.
Definition contract :=
 written /\ (PtwDReady.source env snaps j \/ PtwRecords.path snaps j i false) /\
 forall t u,lookup t u -> nop_valid t /\ translation u.
Theorem records : Priority.event (env j) (env (S j)) (s j) i ->
 contract -> WalkMode.records (s j) (s (S j)) i.
Proof.
 intros E [W [D M]]. destruct (reached W) as (t&u&Q).
 destruct (M t u Q) as [A B]. destruct Q as (R&_&Ctx&Ready&N&[U J]&V&F).
 apply (PtwLineRecords.records _ _ _ _ L E).
 split;[exact (WalkIqRoute.guards _ _ _ _ L t R (Ready A))|].
 split;[destruct D as [D|D];[exact (PtwDReady.path _ _ _ _ L D)|exact D]|].
 destruct R as (a&k&X&C&Y). exists a,k,t,u. split.
 2:{ split;[exact N|]. unfold translation in B. destruct (PtwLineRecords.enabled _).
     - unfold FrontContext.context in Ctx. injection Ctx as Sat Mode. now rewrite Mode in B.
     - exact (bypass_at _ Ctx B). }
 split;[exact X|]. split;[exact C|]. split;[exact Y|lia].
Qed.
End Run.
End FrontWalk.
