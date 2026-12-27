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
From Huma Require Import HumaDutArbProducer HumaDutExDivRoute.
Module StqFastLate.
Local Opaque ArbResults.results Arb.ports WbRobExclusive.routes.
Definition delayed (snapshots:nat->IFF) k a :=
 if late (fst (snapshots k)) a then ArbReplay.replay snapshots a k else 0.
Definition replies (snapshots:nat->IFF) k a :=
 match k with
 | O => []
 | S p => if flag (fst (snapshots k)) PhysicalGuard.running
          then ArbResults.results (fst (snapshots p)) a else []
 end.
Lemma driven start env snapshots p a :
 DutTrace.legal start env snapshots (S p) -> a<>0 ->
 flag (fst (snapshots (S p))) PhysicalGuard.running = true ->
 (late (fst (snapshots (S p))) a = false <-> ArbResults.results (fst (snapshots p)) a = []).
Proof.
 intros L NZ R.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 rewrite <- (ArbResults.quiet _ _ _ H), <- ArbProducer.silent.
 pose proof (ArbHistory.observed_event _ _ _ _ a L NZ) as E.
 unfold Arb.write in E. cbn [ArbHistory.event] in E. rewrite R in E.
 fold (late (fst (snapshots (S p))) a) in E.
 rewrite <- E. destruct (late _ _);split;congruence.
Qed.
Theorem history start env snapshots k a :
 DutTrace.legal start env snapshots k -> a<>0 ->
 delayed snapshots k a = fold_right Z.lor 0 (replies snapshots k a).
Proof.
 intros L NZ. unfold delayed. destruct k as [|p].
 - destruct (late _ _);reflexivity.
 - cbn [replies ArbReplay.replay]. unfold ArbReplay.advance.
   destruct (flag _ _) eqn:R;[|destruct (late _ _);reflexivity].
   pose proof (driven _ _ _ _ _ L NZ R) as E.
   destruct (late _ _) eqn:D.
   + destruct (ArbResults.results _ _);[exfalso;pose proof (proj2 E eq_refl);discriminate|reflexivity].
   + rewrite (proj1 E eq_refl). reflexivity.
Qed.
End StqFastLate.
