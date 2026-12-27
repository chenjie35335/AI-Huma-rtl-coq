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
From Huma Require Import HumaDutStqFastMap HumaDutStqFastCommit.
Module StqFastOlder.
Import StqDataVersion StqFastHistory StqFastCommit.
(* The last architectural writer retired before this store's group.
   The map is read one edge earlier than for a same-group dependency. *)
Theorem older start env snapshots j p k i h s x :
 DutTrace.legal start env snapshots (S k) -> (j<p)%nat ->
 Priority.event (env p) (env (S p)) (fst (snapshots p)) h ->
 RobHistory.redirects env snapshots p ->
 let r := bitSlice x 20 25 in let prev := fst (snapshots (S k)) in
 let st := fst (snapshots j) in let n := RobPhysical.index (fst (snapshots p)) h in
 let a := StqDataPrf.tagno st (rf s) in
 0<r<32 -> (forall l, (l<i)%nat -> StqDataFold.hit prev l r = false) ->
 StqFastMap.previous env snapshots k r p h ->
 (forall t m, WbRobGeneration.origin env snapshots p n t m -> (S (S t)<=j)%nat) ->
 omit st s = false -> fast st a = true -> late st a = false -> active snapshots j k ->
 (forall c, In c live_producers -> StqDataMerge.hit st a c = true -> belongs snapshots j k n a c) ->
 StqFastWriter.coherent snapshots j s (rs2 prev (S k) i x).
Proof.
 intros L J E D rr prev st n a NZ Q P B O F N R A.
 pose proof (proj1 P) as PK.
 pose proof (StqDataTag.prefix _ _ _ _ (S p) L ltac:(lia)) as LP.
 destruct (WbRobFinal.allocated_tag _ _ _ _ _ LP E D h (Nat.le_refl _)) as (t & m & T & _ & Y & G).
 specialize (G j ltac:(pose proof (B t m T);lia)).
 unfold prev. rewrite (StqFastMap.before _ _ _ _ _ _ _ _ L NZ Q P).
 unfold StqFastWriter.coherent. fold st a. rewrite O,F. cbn [fst snd].
 split;[exact N|]. split.
 - unfold fast in F. apply existsb_exists in F as (c & I & U).
   destruct (A c I U) as (w & l & r & M & C & _ & _ & _ & V).
   destruct (Frame.at_edge _ _ _ _ (StqDataTag.prefix _ _ _ _ j L ltac:(lia))) as [d H].
   destruct (StqFastPath.packet _ _ _ _ _ _ _ H M C U) as [W _].
   exact (eq_trans (eq_sym W) (eq_trans V (eq_trans G (eq_sym Y)))).
 - split.
   + unfold omit in O. apply orb_false_iff in O as [_ Z0]. now apply Z.eqb_neq.
   + split;[lia|]. split;[exact R|]. intros c I U.
     destruct (A c I U) as (w & l & r & M & C & Snt & Ex & _).
     exists w,l,r. exact (conj M (conj C (conj Snt Ex))).
Qed.
End StqFastOlder.
