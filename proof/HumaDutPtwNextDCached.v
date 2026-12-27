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
Module PtwDCached.
Import PtwRetire PtwAccess ReadZero.
Local Opaque PtwDCacheRows.table.
Definition hit st c q := In q PtwDLayout.ways /\ exists m xs,
 In (c,m,xs) PtwDCacheRows.table /\ PtwDCache.selected st m xs=Some q.
Definition route (snaps:nat->IFF) c k t :=
 let st:=fst (snaps k) in
 if flag st (id (PtwDport.bypass c)) then k=S t
 else exists q, hit st c q /\ PtwDWrite.last_write snaps k q (S t).
Lemma earlier snaps c k t : route snaps c k t -> (S t<=k)%nat.
Proof.
 unfold route. destruct (flag _ _);[lia|]. intros [q [_ [T _]]]. lia.
Qed.
Lemma delivered start env snaps c k t : DutTrace.legal start env snaps k ->
 In c PtwDport.channels -> flag (fst (snaps k)) (id (PtwDport.enabled c))=true ->
 route snaps c k t -> word (fst (snaps k)) (id (PtwDport.result c))=packet (fst (snaps (S t))) false.
Proof.
 intros L C A. destruct (ExLoadMux.frame _ _ _ _ L) as [d [H U]].
 rewrite (PtwDport.drive _ _ _ H U C A).
 unfold PtwDport.payload,route. destruct (flag _ (id (PtwDport.bypass c))) eqn:B.
 - intros ->. reflexivity.
 - intros (q & [I [m [xs [V K]]]] & W).
   rewrite (PtwDCache.lookup _ _ H U _ _ _ C (PtwDCacheRows.verified _ _ _ V) A B),K.
   exact (PtwDWrite.remembered _ _ _ _ _ _ L I W).
Qed.
Section Run.
Variables (start:State) (env:nat->State) (snaps:nat->IFF) (j:nat).
Let s:=fun n=>fst (snaps n).
Let i:=Slots.slot (env (S j)).
Definition source :=
 request (s (S j)) false=true ->
 exists c k t, In c (PtwDrecords.channels (LoadDecode.store (s (S j)))) /\
 PtwDrobHistory.origin snaps j i k (id (PtwDport.result c)) /\
 flag (s k) (id (PtwDport.enabled c))=true /\ route snaps c k t /\
 flag (s (S t)) 271556=true /\
 PtwDrecords.tags (s j) (word (s (S j)) 212615) (s (S t)).
Definition contract :=
  WalkFtq.guards (s j) i /\ source /\
  exists h k t u, PtwRetire.chain env snaps j h k t /\ PtwRetire.latest snaps t u /\
    (if PtwLineRecords.enabled (s j) then
       exists m v, word (s u) 235493=PA.mode_code m /\ PtwLineRecords.source env snaps u v /\ PtwLineRecords.tags (s j) i (s v) /\
          word (s j) 235493=PA.mode_code m /\ PtwRefRecords.representable (s v) m
     else WalkBare.bypass (s u)).
Hypothesis L:DutTrace.legal start env snaps (S j).
Lemma path : source -> PtwRecords.path snaps j i false.
Proof.
 intros D Q. destruct (D Q) as (c & k & t & I & W & A & B & R & T).
 pose proof (DutEdge.previous _ _ _ _ L) as Prev.
 pose proof (PtwDrobHistory.delivered _ _ _ _ _ _ _ Prev (proj1 (Slots.on_trace _ _ _ _ L)) W) as X.
 destruct W as [_ [N _]].
 pose proof (earlier _ _ _ _ B) as J. exists t. split;[lia|]. split;[exact R|]. split.
 - destruct (PtwLineRecords.capture _ _ _ _ L) as [_ [M _]].
   change (word (s (S j)) 232800=word (s j) 235481) in M.
   destruct T as [Y Z]. split;[exact (eq_trans Y (f_equal (fun x=>bitSlice x 0 20) (eq_sym M)))|exact Z].
 - refine (eq_trans X _).
   exact (delivered _ _ _ _ _ _ (PtwPair.earlier _ _ _ _ L k ltac:(lia)) (PtwDrecords.channel _ _ I) A B).
Qed.
Theorem records : Priority.event (env j) (env (S j)) (s j) i -> contract ->
  WalkMode.records (s j) (s (S j)) i.
Proof.
 intros E [G [D F]]. exact (PtwLineRecords.records _ _ _ _ L E (conj G (conj (path D) F))).
Qed.
End Run.
End PtwDCached.
