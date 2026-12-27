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
Module MemStep.
Definition operand st i x :=
  let r := bitSlice x 20 25 in if r =? 0 then 0 else ReadLanes.bank_read st i r.
Definition mask op := if 8227 =? op then 4294967295 else if 4131 =? op then 65535 else 255.
Lemma masked op a b :
  Z.land a (mask op) = Z.land b (mask op) <->
  a mod 2^(bits op) = b mod 2^(bits op).
Proof.
  assert (M:mask op = Z.ones (bits op)) by
    (unfold mask,bits;destruct (8227 =? op),(4131 =? op);reflexivity).
  assert (W:0 <= bits op) by (unfold bits;destruct (8227 =? op),(4131 =? op);lia).
  rewrite M,!Z.land_ones by exact W. reflexivity.
Qed.
Definition contract snapshots j i :=
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let x := NoWrite.insn prev i in let op := LoadHistory.key x in
  let q := qid prev i in
  (((LdEnable.kind prev i =? 5) = LoadHistory.loads op) /\
   (LdEnable.kind prev i = 5 ->
    bitSlice (LdTrace.report prev i) 38 70 = LoadAddress.address st /\
    bitSlice (LdTrace.report prev i) 0 6 = LoadHistory.bits op)) /\
  (((Npc.ty prev i =? 6) = stores op /\
   (Npc.ty prev i = 18 -> pick prev 5 (Npc.rob i 68) = 2)) /\
  (Npc.ty prev i = 6 ->
    (i = 0%nat -> RobFlags.on prev i 5 = false) /\
    SqNormal.ownership prev i /\ inhibit prev q = false /\
    (lrsc prev q = false \/ sc_pass prev q = true) /\
    replayed snapshots j q 12 32 pa_in = LoadAddress.address st /\
    HumaStore.width (replayed snapshots j q 6 2 func_in) = bits op /\
    Z.land (replayed snapshots j q 2 32 data_in) (mask op) =
      Z.land (operand st i x) (mask op))).
Lemma source_value start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  source st i rs2_data = operand st i (NoWrite.insn prev i).
Proof.
  intros L st prev i. destruct (Slots.on_trace _ _ _ _ L) as [I G].
  destruct (DutRead.read_pair _ _ _ _ L) as (_ & _ & _ & D).
  pose proof (Retire.unique _ _ _ _ _ (G _ rs2_data_checked) D) as Q.
  rewrite (Capture.previous _ _ _ _ _ _ _ L instruction_ff) in Q.
  fold st prev i in Q. unfold operand,NoWrite.insn. rewrite Q.
  destruct (bitSlice _ _ _ =? 0) eqn:F;[|reflexivity].
  apply Z.eqb_eq in F. rewrite F. exact (ReadZero.zero_after _ _ _ _ L i I).
Qed.
Theorem equivalent start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  PhysicalGuard.active st -> CsrIrq.arbitration prev st ->
  (CsrIrq.taken prev = false -> PhysicalChecker.matching prev st i) ->
  LdEnable.trap prev = false ->
  (contract snapshots j i <-> LdStep.normal prev st i /\ SqNormal.contract snapshots j i).
Proof.
  intros L st prev i A C M T. apply orb_false_iff in T as [N S].
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (RdStep.accepted d st prev H A C N S) as E.
  pose proof (FetchLine.previous _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L))) as X.
  fold st prev in X. rewrite <- (M N (or_intror E)) in X. fold (NoWrite.insn prev i) in X.
  pose proof (source_value _ _ _ _ L) as R. fold st prev i in R.
  unfold contract,LdStep.normal,LdStep.payload,LdStep.instruction,SqNormal.contract,SqNormal.decode_ok,raw_key.
  cbv zeta. unfold IFW in st,prev. fold st prev. rewrite X,R,masked. reflexivity.
Qed.
End MemStep.
