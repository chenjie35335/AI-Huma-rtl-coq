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
Module PtwDrecords.
Import PtwRetire PtwAccess ReadZero.
Definition channels (store:bool):=if store then skipn 4 PtwDport.channels else firstn 4 PtwDport.channels.
Lemma channel store c : In c (channels store) -> In c PtwDport.channels.
Proof.
 intro I. rewrite <- (firstn_skipn 4 PtwDport.channels). apply in_or_app.
 destruct store;[now right|now left].
Qed.
Definition tags old va src :=
  stored_r src false=bitSlice (word old 235481) 0 20 /\
  stored_v src false/1024=bitSlice va 22 32 /\
  (HumaWalkChecker.dut_descend (pte (packet src false))=true ->
     stored_v src false mod 1024=bitSlice va 12 22).
Section Run.
Variables (start:State) (env:nat->State) (snaps:nat->IFF) (j:nat).
Let s:=fun n=>fst (snaps n).
Let i:=Slots.slot (env (S j)).
Definition direct c t :=
 PtwDrobHistory.origin snaps j i (S t) (id (PtwDport.result c)) /\
 flag (s (S t)) (id (PtwDport.enabled c))=true /\
 flag (s (S t)) (id (PtwDport.bypass c))=true /\
 flag (s (S t)) 271556=true /\
 tags (s j) (word (s (S j)) 212615) (s (S t)).
Definition source :=
 request (s (S j)) false=true ->
 exists c t, In c (channels (LoadDecode.store (s (S j)))) /\ direct c t.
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
 intros D Q. destruct (D Q) as (c & t & I & W & A & B & R & T).
 pose proof (DutEdge.previous _ _ _ _ L) as Prev.
 pose proof (PtwDrobHistory.delivered _ _ _ _ _ _ _ Prev (proj1 (Slots.on_trace _ _ _ _ L)) W) as X.
 destruct W as [_ [N _]].
 exists t. split;[lia|]. split;[exact R|]. split.
 - destruct (PtwLineRecords.capture _ _ _ _ L) as [_ [M _]].
   change (word (s (S j)) 232800=word (s j) 235481) in M.
   destruct T as [Y Z]. split;[exact (eq_trans Y (f_equal (fun x=>bitSlice x 0 20) (eq_sym M)))|exact Z].
 - destruct (ExLoadMux.frame _ _ _ _ (PtwPair.earlier _ _ _ _ L (S t) ltac:(lia))) as [d [H U]].
   fold s in H,U,X. refine (eq_trans X _).
   refine (eq_trans (PtwDport.drive _ _ _ H U (channel _ _ I) A) _).
   change (PtwDport.payload (s (S t)) c=packet (s (S t)) false). unfold PtwDport.payload. now rewrite B.
Qed.
Theorem records : Priority.event (env j) (env (S j)) (s j) i -> contract ->
  WalkMode.records (s j) (s (S j)) i.
Proof.
 intros E [G [D F]]. exact (PtwLineRecords.records _ _ _ _ L E (conj G (conj (path D) F))).
Qed.
End Run.
End PtwDrecords.
