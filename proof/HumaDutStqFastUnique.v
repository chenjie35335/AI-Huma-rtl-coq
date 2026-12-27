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
From Huma Require Import HumaDutStqFastMixed HumaDutStqFastHistory HumaDutStqFastPath
 HumaDutStqFastBits HumaDutWbRobCommit.
Module StqFastUnique.
Import StqFastMixed StqFastHistory.
(* A lane that writes back before the operand is taken retains its tag
   through the following arbitration. No mask or data predicate needed. *)
Definition reserved (snapshots:nat->IFF) j a :=
 forall p l r, j = S p -> In (l,r) WbRobExclusive.routes ->
 ArbResults.hit (fst (snapshots p)) a l r = true ->
 WbRobExclusive.exclusive snapshots p (S j) a r.
Lemma current start env snapshots j k a c :
 DutTrace.legal start env snapshots j -> winner snapshots j k a c ->
 StqDataMerge.hit (fst (snapshots j)) a c = true ->
 exists l r, In (l,r) WbRobExclusive.routes /\ ArbResults.hit (fst (snapshots j)) a l r = true.
Proof.
 intros L (w & l & r & M & C & Snt & _) G.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (StqFastPath.packet _ _ _ _ _ _ _ H M C G) as [A _].
 exists l,r. split;[exact (WbRobCommit.suffix _ _ _ (in_combine_r _ _ _ _ M))|].
 rewrite (WbRobPacket.route _ _ _ _ _ _ H M),Snt,A,Z.eqb_refl. reflexivity.
Qed.
Lemma separated start env snapshots j a w v :
 DutTrace.legal start env snapshots j -> granted snapshots j a v ->
 reserved snapshots j a -> compatible snapshots j a w.
Proof.
 intros L (_ & _ & _ & _ & C) R c I G p l r E _ T A.
 destruct (current _ _ _ _ _ _ _ L (C _ I G) G) as (l' & r' & K & B).
 destruct (R p l r E T A j l' r' ltac:(lia) K B). lia.
Qed.
Theorem coherent start env snapshots j s w v :
 DutTrace.legal start env snapshots j ->
 let st:=fst (snapshots j) in let a:=StqDataPrf.tagno st (rf s) in
 omit st s = false -> fast st a = true ->
 granted snapshots j a v -> reserved snapshots j a ->
 StqFastMixed.coherent snapshots j s w v.
Proof.
 intros L st a O F C R. unfold StqFastMixed.coherent. fold st a. rewrite O,F.
 exact (conj C (separated _ _ _ _ _ _ _ L C R)).
Qed.
End StqFastUnique.
