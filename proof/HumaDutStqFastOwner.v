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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
Import StqUpdate StqWrite StqTrace.
From Huma Require Import HumaDutStqDataPrf HumaDutStqDataSelect HumaDutReadZero
  HumaDutArb HumaDutArbGate HumaDutArbMerge HumaDutArbMarks HumaDutArbEnable.
Import ReadZero Arb StqDataSelect.
From Huma Require Import HumaDutStqDataPath HumaDutReadRoute.
Import StqDataPath ArbMarks.
From Huma Require Import HumaDutStqDataStage HumaDutStqDataSource HumaDutStqDataForward HumaDutStqDataMerge HumaDutStqDataIssue
 HumaDutStqDataLive HumaDutStqDataProducer HumaDutStqDataResolve HumaDutArbReplay.
Import StqDataMerge StqDataForward.
From Huma Require Import HumaDutArbHistory HumaDutPrf HumaDutPrfBank HumaDutStqDataWitness.
From Huma Require Import HumaDutArbInteger HumaDutArbResults HumaDutArbExec HumaDutArbIssue
  HumaDutWbRob HumaDutWbRobPacket HumaDutWbRobExclusive HumaDutWbRobReply
  HumaDutStqDataTag HumaDutStqDataMatchTag HumaDutStqDataVersion.
Import LoadLogic.
From Huma Require Import HumaDutStqFastPath HumaDutStqFastHistory HumaDutStqFastWriter
 HumaDutWbRobFinal HumaDutWbRobGeneration HumaDutWbRobRetained HumaDutPriority
 HumaDutRobDonePhysical HumaDutRobDoneHistory HumaDutStqDataFold.
From Huma Require Import HumaDutStqFastMap HumaDutStqFastCommit HumaDutStqFastMixed
 HumaDutStqFastUnique.
Module StqFastOwner.
Import StqDataVersion StqFastHistory StqFastCommit.
Lemma sibling prev k i h x :
 bitSlice x 20 25 <> 0 -> prior prev i h (bitSlice x 20 25) ->
 rs2 prev k i x = (k,Prf.preg prev h).
Proof.
 intros N A. unfold rs2. rewrite (proj2 (Z.eqb_neq _ _) N). now apply latest.
Qed.
(* Choose the version using [sibling] or [StqFastMap.before]. The owner
   can retire in an earlier group, or in an earlier slot of the same group.
   Neither path constrains the delayed forwarding comparators. *)
Theorem granted start env snapshots j p k i h s v :
 DutTrace.legal start env snapshots k -> DutTrace.legal start env snapshots (S p) ->
 (j<p<=k)%nat -> (h<=i)%nat ->
 Priority.event (env p) (env (S p)) (fst (snapshots p)) i ->
 RobHistory.redirects env snapshots p ->
 let prev:=fst (snapshots p) in let st:=fst (snapshots j) in
 let n:=RobPhysical.index prev h in let a:=StqDataPrf.tagno st (rf s) in
 v = (k,Prf.preg prev h) ->
 (forall t m, WbRobGeneration.origin env snapshots p n t m -> (S (S t)<=j)%nat) ->
 omit st s = false -> fast st a = true -> active snapshots j k ->
 (forall c, In c live_producers -> StqDataMerge.hit st a c = true -> belongs snapshots j k n a c) ->
 StqFastMixed.granted snapshots j a v.
Proof.
 intros L LP J Hle E D prev st n a -> B O F R A.
 destruct (WbRobFinal.allocated_tag _ _ _ _ _ LP E D h Hle) as (t & m & T & _ & Y & G).
 specialize (G j ltac:(pose proof (B t m T);lia)).
 unfold StqFastMixed.granted. cbn [fst snd]. split.
 - unfold fast in F. apply existsb_exists in F as (c & I & U).
   destruct (A c I U) as (w & l & r & M & C & _ & _ & _ & V).
   destruct (Frame.at_edge _ _ _ _ (StqDataTag.prefix _ _ _ _ j L ltac:(lia))) as [d H].
   destruct (StqFastPath.packet _ _ _ _ _ _ _ H M C U) as [W _].
   exact (eq_trans (eq_sym W) (eq_trans V (eq_trans G (eq_sym Y)))).
 - split.
   + unfold omit in O. apply orb_false_iff in O as [_ Q]. now apply Z.eqb_neq.
   + split;[lia|]. split;[exact R|]. intros c I U.
     destruct (A c I U) as (w & l & r & M & C & Snt & Ex & _).
     exists w,l,r. exact (conj M (conj C (conj Snt Ex))).
Qed.
Theorem use_grant start env snapshots j s w v :
 DutTrace.legal start env snapshots j ->
 let st:=fst (snapshots j) in let a:=StqDataPrf.tagno st (rf s) in
 omit st s = false -> fast st a = true -> StqFastMixed.granted snapshots j a v ->
 (StqFastUnique.reserved snapshots j a \/ StqFastMixed.compatible snapshots j a w) ->
 StqFastMixed.coherent snapshots j s w v.
Proof.
 intros L st a O F G [R|C].
 - exact (StqFastUnique.coherent _ _ _ _ _ _ _ L O F G R).
 - unfold StqFastMixed.coherent. fold st a. rewrite O,F. exact (conj G C).
Qed.
End StqFastOwner.
