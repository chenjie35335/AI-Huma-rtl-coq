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
Module PtwLineRecords.
Import PtwRetire PtwAccess.
Definition enabled old:=(bitSlice (word old 235481) 31 32=?1) && (word old 235493<?3).
Definition tags old i src :=
  stored_r src true=bitSlice (word old 235481) 0 20 /\
  stored_v src true/1024=bitSlice (WalkPa.va old i) 22 32 /\
  (HumaWalkChecker.dut_descend (pte (packet src true))=true ->
     stored_v src true mod 1024=bitSlice (WalkPa.va old i) 12 22).
Lemma mode d st : observed d st ->
  flag st 208516=(word st 232776<?3).
Proof.
  intro H.
  destruct (PhysicalPc.get _ _ H 232776 2 846 810 ltac:(vm_compute;auto)) as [D Y].
  change (0 <= word st 232776 < 4) in D. unfold rd in Y.
  assert (M : PhysicalGuard.read d st 208516 (word st 232776 <? 3)).
  { apply (compute _ _ H 208516 1 11 66 (VExprBinOp VBinLt (node 232776) (RV.lit 2 3)) _ ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite Y.
    assert (word st 232776=0 \/ word st 232776=1 \/ word st 232776=2 \/ word st 232776=3)
      as [-> | [-> | [-> | ->]]] by lia;reflexivity. }
  exact (ReadRoute.bit_value _ _ _ _ M).
Qed.
Section Run.
Variables (start:State) (env:nat->State) (snaps:nat->IFF) (j:nat).
Let s:=fun n=>fst (snaps n).
Let i:=Slots.slot (env (S j)).
Definition source u v :=
  (flag (s u) 177151=true /\ flag (s u) 160006=true /\ v=u) \/
  (exists q, PtwRecent.cached snaps u q v /\ PtwLineHistory.uninterrupted env u v).
Definition contract :=
  WalkFtq.guards (s j) i /\ PtwRecords.path snaps j i false /\
  exists h k t u, chain env snaps j h k t /\ PtwRetire.latest snaps t u /\
    (if enabled (s j) then
       exists m v, word (s u) 235493=PA.mode_code m /\ source u v /\ tags (s j) i (s v) /\
          word (s j) 235493=PA.mode_code m /\ PtwRefRecords.representable (s v) m
     else WalkBare.bypass (s u)).
Hypothesis L:DutTrace.legal start env snaps (S j).
Lemma capture :
  word (s (S j)) 232776=word (s j) 235493 /\ word (s (S j)) 232800=word (s j) 235481 /\
  enabled_i (s (S j))=enabled (s j).
Proof.
  pose proof (proj1 (ModeTrace.captured _ _ _ _ L)) as M.
  change (word (s (S j)) 232776=word (s j) 235493) in M.
  destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  pose proof (EdgeRetire.capture d (s j) (s (S j)) 232800 32 235481 846 834 848 840
    H U ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)) as A.
  assert (B:word (s (S j)) 232800=word (s j) 235481) by (unfold word;rewrite A;reflexivity).
  split;[exact M|]. split;[exact B|].
  destruct (Frame.at_edge _ _ _ _ L) as [a X].
  change ((bitSlice (word (s (S j)) 232800) 31 32=?1) && flag (s (S j)) 208516 =enabled (s j)).
  rewrite (mode a (s (S j)) X),M,B. reflexivity.
Qed.
Theorem records : Priority.event (env j) (env (S j)) (s j) i -> contract ->
  WalkMode.records (s j) (s (S j)) i.
Proof.
  intros E (G & D & h & k & t & u & C & N & O).
  apply (PtwRefRecords.records _ _ _ _ L E). split;[exact G|]. split;[exact D|].
  exists h,k,t,u. split;[exact C|]. split;[exact N|].
  destruct capture as (M & A & B).
  rewrite <- B in O. change (if enabled_i (s (S j)) then
       exists m v, effective (s u) true=PA.mode_code m /\ PtwIwalk.source snaps u v /\ matching_itlb snaps j v /\
          word (s (S j)) 232776=PA.mode_code m /\ PtwRefRecords.representable (s v) m
     else WalkBare.bypass (s u)).
  destruct (enabled_i (s (S j)));[|exact O].
  destruct O as (m & v & F & Y & K & W & Z0).
  exists m,v. split;[exact F|]. split.
  - destruct Y as [X|[q [X T]]];[left;exact X|].
    destruct (PtwRetire.routed _ _ _ _ L _ _ _ _ C N) as [J _].
    exact (PtwLineHistory.source _ _ _ _ _ _ (PtwPair.earlier _ _ _ _ L u ltac:(lia)) X T).
  - split;[|exact (conj (eq_trans M W) Z0)].
    pose proof (PtwPage.pcmatch _ _ _ _ L (WalkFtq.aligned _ _ _ _ L E G)) as P.
    change (word (s (S j)) 104617=WalkPa.va (s j) i) in P.
    change (stored_r (s v) true=bitSlice (word (s (S j)) 232800) 0 20 /\
       stored_v (s v) true/1024=bitSlice (word (s (S j)) 104617) 22 32 /\
       (HumaWalkChecker.dut_descend (pte (packet (s v) true))=true ->
         stored_v (s v) true mod 1024=bitSlice (word (s (S j)) 104617) 12 22)). rewrite P.
    rewrite A. exact K.
Qed.
End Run.
End PtwLineRecords.
