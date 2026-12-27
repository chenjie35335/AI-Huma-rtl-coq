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
From Huma Require Import HumaDutFrontPacket.
From Huma Require Import HumaDutPtwNextQuery HumaDutFrontWalk HumaDutRefinement HumaDutFrontWindow HumaDutMatchSource.
From Huma Require Import HumaDutFrontRetired HumaDutPtwNextRecords.
Module FrontTranslation.
Import MatchFront.
Section Run.
Variables (env:nat->State) (s:nat->IFF) (j:nat).
Let i:=Slots.slot (env (S j)).
Let q:=MatchFtqRead.ftq (cycle s j) i.
Definition sent := exists u,MatchSource.provenance_at env s j i=Sent u.
Definition linked :=
 (PtwQuery.request (cycle s (S j)) true=true /\ (PtwRetire.contract env s j \/ PtwItlb.contract env s j)) \/
 PtwLookupRecords.contract env s j \/ PtwIwalk.contract env s j \/
 PtwRefRecords.contract env s j \/ PtwLineRecords.contract env s j \/
 PtwDrecords.contract env s j \/ (FrontWalk.contract env s j \/ PtwDReady.contract env s j).
Definition bare :=
 (pick (cycle s j) 1 WalkBare.satp =? 1)=false /\
 ((FrontWalk.direct env s j \/ FrontIq.history env s j \/ WalkIqRoute.history env s j) \/
   (WalkFtq.guards (cycle s j) i /\ WalkIqOrigin.origin env s j)).
Definition prior_contract :=
 linked \/ bare \/ ((sent \/ FrontPacket.initialized env s j q) /\ Refinement.translation env s j i).
Lemma dispatched h k :
 MatchFtqOrigin.last_write s j q h -> source env s h=Some k -> sent.
Proof.
 intros W X. unfold source in X. unfold sent,MatchSource.provenance_at.
 unfold q in W. rewrite (FrontPacket.last _ _ _ _ _ W).
 destruct (allocation env s h);[discriminate|eauto].
Qed.
Lemma chain h k t : PtwRetire.chain env s j h k t -> sent.
Proof. intros [W [X _]]. exact (dispatched _ _ W X). Qed.
Variable init:State.
Hypothesis L:DutTrace.legal init env s (S j).
Lemma known : FrontPacket.initialized env s j q -> sent.
Proof.
 intro A. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Stq.on_trace _ _ _ _ P) as [d [H U]].
 exact (FrontOrigin.sent _ _ _ _ i P (FrontPacket.known _ _ _ _ _ P
   (proj1 (MatchFtqRead.read _ _ _ H U (proj1 (Slots.on_trace _ _ _ _ L)))) A)).
Qed.
Lemma origin : linked -> sent.
Proof.
 intros [[Ask [R|R]]|[R|[R|[R|[R|[R|[R|R]]]]]]].
 - destruct R as [_ [X _]]. destruct (X Ask) as (h&k&t&u&Witness&_). exact (chain _ _ _ Witness).
 - destruct R as [_ [X _]]. destruct (X Ask) as (h&k&t&u&v&Witness&_). exact (chain _ _ _ Witness).
 - destruct R as (_&_&h&k&t&u&Witness&_). exact (chain _ _ _ Witness).
 - destruct R as (_&_&h&k&t&u&Witness&_). exact (chain _ _ _ Witness).
 - destruct R as (_&_&h&k&t&u&Witness&_). exact (chain _ _ _ Witness).
 - destruct R as (_&_&h&k&t&u&Witness&_). exact (chain _ _ _ Witness).
 - destruct R as (_&_&h&k&t&u&Witness&_). exact (chain _ _ _ Witness).
 - exact (known (proj1 R)).
 - destruct R as (_&_&h&k&t&u&Witness&_). exact (chain _ _ _ Witness).
Qed.
Theorem prior_reduce : prior_contract -> sent /\ Refinement.translation env s j i.
Proof.
 intros [R|[[B T]|[[A|A] V]]].
 - split;[exact (origin R)|right;right;left].
   destruct R as [[_ [P|P]]|P];[left|right;left|right;right];exact P.
 - split.
   + destruct T as [[[W _]|[[W _]|(t&(h&k&X&Y&_)&_)]]|(_&h&k&t&X&Y&_)].
     * exact (known W).
     * exact (FrontOrigin.sent _ _ _ _ _ (DutEdge.previous _ _ _ _ L) W).
     * exact (dispatched _ _ X Y).
     * exact (dispatched _ _ X Y).
   + right;right;right. split;[exact B|]. destruct T as [[F|F]|F].
     * left. right. exact (FrontWalk.bypass _ _ _ _ L F).
     * left. exact F.
     * right. right. exact F.
 - exact (conj A V).
 - exact (conj (known A) V).
Qed.
Definition memory :=
 (((pick (cycle s j) 1 WalkBare.satp =? 1)=false /\ WalkBare.bypass (FrontWalk.issued env s j)) \/
  ((PtwDReady.source env s j \/ PtwRecords.path s j i false) /\
    forall t u,FrontWalk.lookup env s j t u -> FrontWalk.translation env s j u)).
Definition buffered := (FrontRetired.buffered env s j i \/ FrontRetired.route env s j i) /\ memory.
Definition contract := prior_contract \/ buffered.
Theorem reduce : contract -> sent /\ Refinement.translation env s j i.
Proof.
 intros [P|[B X]];[exact (prior_reduce P)|].
 pose proof (DutEdge.previous _ _ _ _ L) as Prev.
 assert (R:FrontRetired.route env s j i) by (destruct B as [B|B];[exact (FrontRetired.locate _ _ _ _ _ Prev B)|exact B]).
 pose proof (FrontRetired.initialized _ _ _ _ _ Prev R) as W.
 assert (N:forall t,FrontWalk.nop_valid env s j t).
 { intros t _. right. exact (proj2 (FrontRetired.reduce _ _ _ _ _ Prev R)). }
 apply prior_reduce. destruct X as [[K A]|[D F]].
 - right;left. split;[exact K|]. left;left. exact (conj W (conj A (fun t _ _=>N t))).
 - left. right;right;right;right;right;right;left.
   exact (conj W (conj D (fun t u H=>conj (N t) (F t u H)))).
Qed.
End Run.
End FrontTranslation.
