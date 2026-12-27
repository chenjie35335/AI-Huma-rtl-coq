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
From Huma Require Import HumaDutStqFastCode.
Module StqFastSingle.
(* These are the actual sampled checker inputs. The strobe is not a
   checker port. Its lane semantics are compared separately below. *)
Theorem captures start env snapshots j :
 DutTrace.legal start env snapshots (S j) ->
 let st:=fst (snapshots (S j)) in let prev:=fst (snapshots j) in
 let i:=Slots.slot (env (S j)) in let q:=qid prev i in
 DutTrace.signal st 103992 32 (pa prev q) /\
 DutTrace.signal st 104019 6 (HumaStore.width (func prev q)) /\
 DutTrace.signal st 104048 32 (StqTrace.operand prev q).
Proof.
 intros L st prev i q. pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 destruct (StqTrace.on_trace _ _ _ _ i P I) as (_ & _ & W & A & D).
 unfold q,prev. rewrite <- A,<- W,<- D.
 exact (conj (proj2 (Priority.capture _ _ _ _ L _ _ st_addr_checked st_addr_ff))
       (conj (proj2 (Priority.capture _ _ _ _ L _ _ st_width_checked st_width_ff))
             (proj2 (Priority.capture _ _ _ _ L _ _ st_data_checked st_data_ff)))).
Qed.
Lemma lane f a data op rs :
 HumaStore.width f = bits op -> HumaStore.aligned f (a mod 4) ->
 (StoreLanes.correct f a data op rs <-> data mod 2^(bits op) = rs mod 2^(bits op)).
Proof.
 intros W A.
 destruct (HumaStore.aligned_lanes _ _ A) as [D [_ [_ [T [U _]]]]].
 unfold StoreLanes.correct. cbv zeta.
 rewrite <- (MemStep.masked _ _ _).
 assert (M:HumaStore.spec_mask (bits op) = MemStep.mask op).
 { unfold MemStep.mask,bits. destruct (8227 =? op),(4131 =? op);reflexivity. }
 rewrite <- W at 2. rewrite (HumaStore.aligned_readback _ _ _ A),W,M.
 split;[intros [_ E];exact E|]. intro E. split;[|exact E].
 rewrite U,T,<- W,D.
 replace (8*2^f/8) with (2^f) by (rewrite Z.mul_comm,Z.div_mul by lia;reflexivity).
 reflexivity.
Qed.
Definition physical prev st i :=
 let q:=qid prev i in StoreLanes.correct (func prev q) (pa prev q)
    (StqTrace.operand prev q) (raw_key st i) (StoreDecodeData.rs2 st).
Definition path env (snapshots:nat->IFF) j i :=
 let prev:=fst (snapshots j) in let st:=fst (snapshots (S j)) in let q:=qid prev i in
 StqStaWitness.width_path env snapshots j q (LoadFetch.raw st i) /\
 HumaStore.aligned (func prev q) (pa prev q mod 4).
Theorem field23 start env snapshots j i :
 DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
 let st:=fst (snapshots (S j)) in let prev:=fst (snapshots j) in
 (fires st i = true -> path env snapshots j i) ->
 (StoreSingle.field env snapshots j i 23 <-> (fires st i = true -> physical prev st i)).
Proof.
 intros L I st prev K.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (proj1 (StqTrace.on_trace _ _ _ _ i P I)) as Q.
 pose proof (proj1 (StqHistory.on_trace _ _ _ _ _ P Q)) as D.
 assert (A:fires st i=true ->
   (physical prev st i <-> replayed snapshots j (qid prev i) 2 32 data_in mod 2^(bits (raw_key st i)) =
     StoreDecodeData.rs2 st mod 2^(bits (raw_key st i)))).
 { intro F. destruct (K F) as [Y Z]. unfold fires in F.
   apply andb_true_iff in F as [F _]. apply andb_true_iff in F as [_ S].
   destruct (StqFastCode.decoded _ _ _ _ _ _ P Q S Y) as (_ & _ & _ & W).
   unfold physical. fold prev in D. rewrite <- D. apply lane;assumption. }
 split;intros T F;[exact (proj2 (A F) (T F))|exact (proj1 (A F) (T F))].
Qed.
Theorem checker23 start env snapshots j :
 DutTrace.legal start env snapshots (S j) ->
 let st:=fst (snapshots (S j)) in let prev:=fst (snapshots j) in
 let i:=Slots.slot (env (S j)) in
 (Priority.event (env j) (env (S j)) prev i -> fires st i = true ->
   path env snapshots j i /\ physical prev st i) ->
 PhysicalEvent.passes st 23.
Proof.
 intros L st prev i C. refine (StoreSingle.on_trace _ _ _ _ 23%nat L ltac:(cbn;auto) _).
 intro E. pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 apply (proj2 (field23 _ _ _ _ _ L I (fun F=>proj1 (C E F)))).
 exact (fun F=>proj2 (C E F)).
Qed.
End StqFastSingle.
