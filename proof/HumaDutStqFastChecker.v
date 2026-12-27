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
From Huma Require Import HumaDutStqHistory HumaDutStoreBus HumaDutStoreDecode
 HumaDutStoreDecodeData HumaDutLoadAddress.
From Huma Require Import HumaDutStqCommit HumaDutStqGates0 HumaDutStqGates1
  HumaDutStqEffects HumaDutLoadHistory HumaDutLoadFetch HumaDutLoadDecode
  HumaDutNpc HumaDutNpcRob HumaDutEdgeRetire.
Import StqTrace StqCommit StqHistory StqWrite.
From Huma Require Import HumaDutStqProtocol HumaDutReadRoute.
Import StqProtocol LoadLogic.
From Huma Require Import HumaDutSqWbd HumaDutSqCursor.
Import SqWbd SqCursor.
From Huma Require Import HumaDutSqGates.
Import SqGates.
From Huma Require Import HumaDutSqPrefix HumaDutCsrIrq HumaDutLdEnable HumaDutRobFlags.
From Huma Require Import HumaDutSqFlush HumaDutUpstream.
From Huma Require Import HumaDutSqNormal HumaDutNoWrite HumaDutLdStep HumaDutRdStep HumaDutChecker
  HumaDutRead HumaDutReadLanes HumaDutReadZero HumaDutRetire HumaDutFetchLine HumaDutLdTrace HumaDutCapture0.
From Huma Require Import HumaDutMemStep HumaDutStqDataHistory HumaDutStqDataBridge.
From Huma Require Import HumaDutStqDataMem HumaDutSqNextPermit.
From Huma Require Import HumaDutSqNextMem HumaDutStqDataIssue HumaDutStqDataExecute.
From Huma Require Import HumaDutStqDataFinal HumaDutExLoadFields.
From Huma Require Import HumaDutStqDataResolve HumaDutStqDataResolved.
From Huma Require Import HumaDutSqNextReplay HumaDutPriority HumaDutMatchReplay.
From Huma Require Import HumaDutSqNormal HumaDutSqNextGeneration HumaDutReadTrace HumaDutStoreTrace HumaDutCsrEvent HumaDutStqStaResult HumaDutStqStaHistory.
From Huma Require Import HumaDutStoreSingle HumaDutStoreLanes HumaDutStqStaWitness
 HumaDutStqStaReference HumaDutStqStaReg HumaDutStqStaFields.
From Huma Require Import HumaDutStqFastCode HumaDutStqFastSingle HumaDutStqFastOutputs.
Module StqFastChecker.
(* Diagnostic outputs are sampled before the action edge. This predicate
   uses their actual bit slices, including the carry bit of the full
   strobe. It does not describe coalesced DCache or AXI traffic. *)
Definition observed_payload prev i op rs :=
 let q:=qid prev i in let off:=pa prev q mod 4 in
 let m:=StqFastOutputs.mask prev i in
 m = MemStep.mask op /\ m = HumaStore.spec_mask (bits op) /\
 StqFastOutputs.full prev i = StqFastOutputs.strb prev i /\
 StqFastOutputs.strb prev i = Z.shiftl (Z.ones (bits op / 8)) off /\
 Z.shiftr (StqFastOutputs.aligned_data prev i) (8*off) mod 2^(bits op) = Z.land rs m.
Lemma bridge start env snapshots j i x rs :
 DutTrace.legal start env snapshots j -> (i<8)%nat ->
 let prev:=fst (snapshots j) in let q:=qid prev i in
 let op:=LoadHistory.key x in let f:=func prev q in
 stores op = true -> StqStaWitness.width_path env snapshots j q x ->
 HumaStore.aligned f (pa prev q mod 4) ->
 (observed_payload prev i op rs <->
 StoreLanes.correct f (pa prev q) (StqTrace.operand prev q) op rs).
Proof.
 intros L I prev q op f S W A.
 pose proof (proj1 (StqTrace.on_trace _ _ _ _ i L I)) as Q.
 destruct (StqFastCode.decoded _ _ _ _ _ _ L Q S W) as (_ & _ & N & X).
 destruct (StqFastOutputs.on_trace _ _ _ _ i L I) as (M & D & F & B).
 fold prev q f in M,D,F,B,X. fold op in X.
 destruct (HumaStore.aligned_lanes _ _ A) as (_ & _ & _ & _ & U & _).
 assert (Y:HumaStore.mask (bits op) = MemStep.mask op /\
           MemStep.mask op = HumaStore.spec_mask (bits op)).
 { unfold MemStep.mask,bits. destruct (8227 =? op),(4131 =? op);split;reflexivity. }
 unfold observed_payload,StoreLanes.correct. cbv zeta. fold q.
 rewrite M,D,B,F,U,X,(proj1 Y). split.
 - intros (_ & _ & _ & T & V). exact (conj T V).
 - intros [T V]. exact (conj eq_refl (conj (proj2 Y) (conj eq_refl (conj T V)))).
Qed.
Theorem field23 start env snapshots j i :
 DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
 let st:=fst (snapshots (S j)) in let prev:=fst (snapshots j) in
 (fires st i=true -> StqFastSingle.path env snapshots j i) ->
 (StoreSingle.field env snapshots j i 23 <->
 (fires st i = true -> observed_payload prev i (raw_key st i) (StoreDecodeData.rs2 st))).
Proof.
 intros L I st prev K. rewrite (StqFastSingle.field23 _ _ _ _ _ L I K).
 assert (A:fires st i=true ->
   (observed_payload prev i (raw_key st i) (StoreDecodeData.rs2 st) <->
    StqFastSingle.physical prev st i)).
 { intro F. destruct (K F) as [W T]. unfold fires in F.
   apply andb_true_iff in F as [F _]. apply andb_true_iff in F as [_ S].
   exact (bridge _ _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I S W T). }
 split;intros T F;[exact (proj2 (A F) (T F))|exact (proj1 (A F) (T F))].
Qed.
Theorem checker23 start env snapshots j :
 DutTrace.legal start env snapshots (S j) ->
 let st:=fst (snapshots (S j)) in let prev:=fst (snapshots j) in
 let i:=Slots.slot (env (S j)) in
 (Priority.event (env j) (env (S j)) prev i -> fires st i = true ->
   StqFastSingle.path env snapshots j i /\
   observed_payload prev i (raw_key st i) (StoreDecodeData.rs2 st)) ->
 PhysicalEvent.passes st 23.
Proof.
 intros L st prev i C. refine (StoreSingle.on_trace _ _ _ _ 23%nat L ltac:(cbn;auto) _).
 intro E. pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 apply (proj2 (field23 _ _ _ _ _ L I (fun F=>proj1 (C E F)))).
 exact (fun F=>proj2 (C E F)).
Qed.
End StqFastChecker.
