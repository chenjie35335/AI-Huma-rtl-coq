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
From Huma Require Import HumaDutExDivRoute HumaDutWbRobCommit HumaDutArbProducer HumaDutStqFastPath.
Module StqFastHistory.
Definition winner (snapshots:nat->IFF) j k a c :=
 exists w l r, In (w,(l,r)) WbRob.mapping /\
 StqFastPath.connects (fst (snapshots j)) c (ReadZero.id (WbRob.packet w)) (ReadZero.id (ArbExec.result r)) /\
 WbRobPacket.sent (fst (snapshots j)) w = true /\
 WbRobExclusive.exclusive snapshots j k a r.
Definition active (snapshots:nat->IFF) j k :=
 forall n, (j<n<=k)%nat -> flag (fst(snapshots n)) PhysicalGuard.running = true.
Lemma value start env snapshots j k a c :
 DutTrace.legal start env snapshots k -> (j<k)%nat -> active snapshots j k ->
 winner snapshots j k a c -> StqDataMerge.hit (fst (snapshots j)) a c = true ->
 ArbReplay.replay snapshots a k = StqDataMerge.read (fst (snapshots j)) 32 (x c).
Proof.
 intros L B R (w & l & r & M & C & Snt & U) G.
 destruct (Frame.at_edge _ _ _ _ (StqDataTag.prefix _ _ _ _ j L ltac:(lia))) as [d H].
 destruct (StqFastPath.packet _ _ _ _ _ _ _ H M C G) as [T V]. rewrite V.
 pose proof (WbRobPacket.route _ _ _ _ _ a H M) as A. rewrite Snt,T,Z.eqb_refl in A.
 pose proof (WbRobCommit.suffix _ _ _ (in_combine_r _ _ _ _ M)) as I.
 pose proof (ExDivRoute.choose _ _ _ _ _ _ I A) as J.
 apply (proj1 (ArbReplay.latest _ _ _ _ _ _ L)).
 exists (S j). split;[lia|]. split.
 - cbn [ArbHistory.event]. rewrite (R (S j) ltac:(lia)). apply ArbProducer.produced.
   apply (proj2 (ArbResults.agree _ _ _ _ H)). split.
   + intro E. unfold ArbResults.results in E. rewrite E in J. contradiction.
   + intros z Z. destruct (WbRobExclusive.from_lane _ _ _ _ _ Z) as (l' & r' & P & F & ->).
     destruct (U j l' r' ltac:(lia) P F) as [_ ->]. reflexivity.
 - intros [|p] D;[lia|]. cbn [ArbHistory.event]. rewrite (R (S p) ltac:(lia)).
   apply ArbProducer.silent.
   destruct (Frame.at_edge _ _ _ _ (StqDataTag.prefix _ _ _ _ p L ltac:(lia))) as [d' H'].
   apply (proj2 (ArbResults.quiet _ _ _ H')).
   destruct (ArbResults.results _ _) as [|z zs] eqn:E;[reflexivity|].
   assert (X:In z (ArbResults.results (fst(snapshots p)) a)) by (rewrite E;now left).
   destruct (WbRobExclusive.from_lane _ _ _ _ _ X) as (l' & r' & P & F & _).
   destruct (U p l' r' ltac:(lia) P F). lia.
Qed.
End StqFastHistory.
