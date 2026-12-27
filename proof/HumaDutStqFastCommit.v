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
Module StqFastCommit.
Import StqDataVersion StqFastHistory.
Definition prior prev i h r :=
 (h<i)%nat /\ StqDataFold.hit prev h r = true /\
 forall p, (h<p<i)%nat -> StqDataFold.hit prev p r = false.
Lemma latest prev k i h r :
 prior prev i h r -> version prev k i r = (k,Prf.preg prev h).
Proof.
 induction i as [|i IH];intros (B & H & A);[lia|].
 cbn [version]. destruct (Nat.eq_dec h i) as [->|N];[now rewrite H|].
 rewrite (A i ltac:(lia)). apply IH. split;[lia|]. split;[exact H|]. intros. apply A. lia.
Qed.
Definition belongs (snapshots:nat->IFF) j k n a c :=
 let st := fst (snapshots j) in
 exists w l r, In (w,(l,r)) WbRob.mapping /\
 StqFastPath.connects st c (ReadZero.id (WbRob.packet w)) (ReadZero.id (ArbExec.result r)) /\
 WbRobPacket.sent st w = true /\
 WbRobExclusive.exclusive snapshots j k a r /\
 Z.to_nat (WbRob.rob_idx st w) = n /\ WbRob.regtag st w = WbRobRetained.recorded_tag st n.
(* A store may depend on a previous slot retiring on the same edge.
   Identify that slot by architectural destination, and authenticate the
   forwarding packet using its live ROB entry at the producer edge. *)
Theorem sibling start env snapshots j k i h s x :
 DutTrace.legal start env snapshots (S k) -> (j<k)%nat ->
 Priority.event (env k) (env (S k)) (fst (snapshots k)) i ->
 RobHistory.redirects env snapshots k ->
 let prev := fst (snapshots k) in let st := fst (snapshots j) in
 let n := RobPhysical.index prev h in let a := StqDataPrf.tagno st (rf s) in
 bitSlice x 20 25 <> 0 -> prior prev i h (bitSlice x 20 25) ->
 (forall t m, WbRobGeneration.origin env snapshots k n t m -> (S (S t)<=j)%nat) ->
 omit st s = false -> fast st a = true -> late st a = false -> active snapshots j k ->
 (forall c, In c live_producers -> StqDataMerge.hit st a c = true -> belongs snapshots j k n a c) ->
 StqFastWriter.coherent snapshots j s (rs2 prev k i x).
Proof.
 intros L J E D prev st n a NZ P B O F N R A.
 destruct (WbRobFinal.allocated_tag _ _ _ _ _ L E D h ltac:(pose proof (proj1 P);lia))
   as (t & m & T & _ & Y & G).
 specialize (G j ltac:(pose proof (B t m T);lia)).
 unfold StqFastWriter.coherent,rs2. fold st a.
 rewrite (proj2 (Z.eqb_neq _ _) NZ),(latest _ _ _ _ _ P),O,F. cbn [fst snd].
 split;[exact N|]. split.
 - unfold fast in F. apply existsb_exists in F as (c & I & U).
   destruct (A c I U) as (w & l & r & M & C & _ & _ & _ & V).
   destruct (Frame.at_edge _ _ _ _ (StqDataTag.prefix _ _ _ _ j L ltac:(lia))) as [d H].
   destruct (StqFastPath.packet _ _ _ _ _ _ _ H M C U) as [W _].
   exact (eq_trans (eq_sym W) (eq_trans V (eq_trans G (eq_sym Y)))).
 - split.
   + unfold omit in O. apply orb_false_iff in O as [_ Q]. now apply Z.eqb_neq.
   + split;[exact J|]. split;[exact R|]. intros c I U.
     destruct (A c I U) as (w & l & r & M & C & Snt & Ex & _).
     exists w,l,r. exact (conj M (conj C (conj Snt Ex))).
Qed.
End StqFastCommit.
