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
Module StqFastCode.
(* The byte-width function maps both 2 and 3 to 32 bits on RV32.
   Prove the raw two-bit code from the winning STA, before that map. *)
Lemma carried env snapshots j q x :
 StqStaWitness.width_path env snapshots j q x ->
 StqStaHistory.func env snapshots j q = LoadHistory.funct3 x mod 8 mod 4.
Proof.
 unfold StqStaWitness.width_path,StqStaHistory.func.
 induction j as [|k IH];[contradiction|].
 cbn [StqStaHistory.follow StqStaWitness.latest]. intros [A K]. unfold StqStaHistory.mode at 1.
 rewrite A. destruct (StqStaReplay.winner env snapshots k q) as [p|];[|exact (IH K)].
 cbn [option_map update_value]. assert (G:0<=LoadHistory.funct3 x<2^3).
 { unfold LoadHistory.funct3. rewrite bitSlice_alt by lia. unfold bitSlice'. apply Z.mod_pos_bound;lia. }
 rewrite (StqStaWitness.carried _ _ _ _ StqStaReg.size _ G K). reflexivity.
Qed.
Lemma code x :
 stores (LoadHistory.key x) = true ->
 let f:=LoadHistory.funct3 x in
 (f=0 \/ f=1 \/ f=2) /\ f mod 8 mod 4 = f.
Proof.
 rewrite <- StqStaReference.key_funct. unfold stores. rewrite !orb_true_iff,!Z.eqb_eq.
 intros [<- | [<- | <-]];vm_compute;intuition congruence.
Qed.
Theorem decoded start env snapshots j q x :
 DutTrace.legal start env snapshots j -> 0<=q<64 ->
 stores (LoadHistory.key x) = true -> StqStaWitness.width_path env snapshots j q x ->
 let f:=StqTrace.func (fst (snapshots j)) q in
 f = LoadHistory.funct3 x /\ (f=0 \/ f=1 \/ f=2) /\ f<>3 /\
 HumaStore.width f = bits (LoadHistory.key x).
Proof.
 intros L Q S W f. destruct (StqHistory.on_trace _ _ _ _ _ L Q) as (_ & _ & A).
 destruct (StqStaHistory.history _ _ _ _ _ L Q) as (_ & B & _).
 destruct (code _ S) as [C D]. unfold f. rewrite A,B.
 split;[now rewrite (carried _ _ _ _ _ W)|].
 split;[now rewrite (carried _ _ _ _ _ W),D|].
 split;[rewrite (carried _ _ _ _ _ W),D;lia|exact (StqStaWitness.size_ok _ _ _ _ _ S W)].
Qed.
Example width_alias :
 HumaStore.width 3 = HumaStore.width 2 /\
 HumaStore.strb 3 0 = 0 /\ HumaStore.strb 2 0 = 15.
Proof. repeat split;reflexivity. Qed.
Theorem on_trace start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in let q := qid prev i in
  let x := NoWrite.insn prev i in
  PhysicalGuard.active st -> CsrIrq.arbitration prev st ->
  PhysicalChecker.matching prev st i -> LdEnable.trap prev = false ->
  MemStep.contract snapshots j i -> Npc.ty prev i = 6 ->
  StqStaWitness.width_path env snapshots j q x ->
  pa prev q mod 4096 = LoadAddress.va st mod 4096 /\
  func prev q = LoadHistory.funct3 x /\ func prev q <> 3 /\
  StoreLanes.correct (func prev q) (pa prev q) (StqTrace.operand prev q)
    (LoadHistory.key x) (MemStep.operand st i x).
Proof.
 intros L st prev i q x A C M T K Ty W.
 destruct (StoreLanes.on_trace _ _ _ _ L A C M T K Ty) as [Page R].
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (proj1 (StqTrace.on_trace _ _ _ _ i P I)) as Q.
 destruct K as [_ [[D _] _]]. change ((Npc.ty prev i =? 6) = stores (LoadHistory.key x)) in D.
 rewrite Ty,Z.eqb_refl in D.
 destruct (decoded _ _ _ _ _ _ P Q (eq_sym D) W) as (F & _ & N & _).
 exact (conj Page (conj F (conj N (proj2 R N)))).
Qed.
End StqFastCode.
