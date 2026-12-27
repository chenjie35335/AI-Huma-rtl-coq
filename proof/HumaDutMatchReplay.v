From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutStq HumaDutMatchWrite HumaDutMatchRead HumaDutMatchHistory
  HumaDutMatchOrigin HumaDutMatchTree HumaDutMatchDispatch HumaDutMatchMux
  HumaDutMatchRoutes HumaDutMatchLatch HumaDutMatchPath HumaDutLoadCore HumaDutLoadDecode
  HumaDutChecker HumaDutPriority HumaDutStqWrite.
Import LoadLogic MatchWrite MatchDispatch MatchMux MatchPath MatchHistory.
Module MatchReplay.
(* Every dispatched instruction is identified by the winning bank selector
   and the previous clock's dispatch input. Reset and empty mux arms are
   represented explicitly. No assumption of a live allocation is needed. *)
Definition at_cycle (snapshots:nat->IFF) j := fst (snapshots j).
Definition input_packet snapshots l k :=
  match chosen (at_cycle snapshots (S l)) (MatchPath.route k) with
  | Some lane => MatchLatch.packet (word (at_cycle snapshots l) (MatchLatch.source lane))
  | None => (0,0,0)
  end.
Fixpoint trace (snapshots:nat->IFF) (j:nat) k r :=
  match j with
  | O => 0
  | S h =>
    match h with
    | O => 0
    | S l =>
      let dispatch := at_cycle snapshots h in
      if flag dispatch PhysicalGuard.running then
        if flag dispatch (id (enable r)) then fst (fst (input_packet snapshots l k))
        else trace snapshots h k r
      else 0
    end
  end.
Lemma sized : List.length rows = 128%nat.
Proof. reflexivity. Qed.
Local Opaque rows.
Lemma selected_cell start env snapshots j k r :
  DutTrace.legal start env snapshots (S j) ->
  nth_error rows k = Some r ->
  old (at_cycle snapshots (S j)) r = trace snapshots (S j) k r.
Proof.
  intros L R. pose proof (proj1 (Forall_forall _ _) checked _ (nth_error_In _ _ R)) as C.
  induction j as [|l IH].
  - destruct (edge _ _ _ _ _ L C) as [A B]. unfold at_cycle. rewrite A,(B eq_refl). reflexivity.
  - pose proof (DutEdge.previous _ _ _ _ L) as P.
    specialize (IH P). unfold at_cycle in IH |- *.
    rewrite (proj1 (edge _ _ _ _ _ L C)). unfold MatchHistory.port.
    change (match (if flag (fst (snapshots (S l))) PhysicalGuard.running then
      if flag (fst (snapshots (S l))) (id (enable r)) then Some (pick (fst (snapshots (S l))) 32 (payload r)) else None else Some 0) with Some v => v | None => old (fst (snapshots (S l))) r end = if flag (fst (snapshots (S l))) PhysicalGuard.running then
      if flag (fst (snapshots (S l))) (id (enable r)) then fst (fst (input_packet snapshots l k))
      else trace snapshots (S l) k r else 0).
    destruct (flag (fst (snapshots (S l))) PhysicalGuard.running); [|reflexivity].
    destruct (flag (fst (snapshots (S l))) (id (enable r))); [|exact IH].
    rewrite (write_word _ _ C), (packet_at_write _ _ _ _ _ _ P R). reflexivity.
Qed.
Definition dispatched snapshots j i :=
  let k := Z.to_nat (MatchRead.robid (at_cycle snapshots j) i) in
  match nth_error rows k with
  | Some r => trace snapshots j k r
  | None => 0
  end.
Lemma exact_word start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  Capture.prior (at_cycle snapshots (S j)) i instruction instruction_in =
  dispatched snapshots (S j) i.
Proof.
  intros L I. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
  destruct (MatchRead.read _ _ _ H U I) as [B A].
  unfold at_cycle. rewrite A. unfold MatchRead.at_index,dispatched,at_cycle.
  rewrite MatchHistory.layout.
  set (k := Z.to_nat (MatchRead.robid (fst (snapshots (S j))) i)).
  destruct (nth_error rows k) as [r|] eqn:R.
  - pose proof (nth_error_map (old (fst (snapshots (S j)))) k rows) as N.
    rewrite R in N. cbn [option_map] in N. rewrite (nth_error_nth _ _ 0 N).
    exact (selected_cell _ _ _ _ _ _ L R).
  - apply nth_error_None in R. rewrite sized in R. unfold k in R. lia.
Qed.
Definition instruction_path snapshots j i :=
  let st := at_cycle snapshots (S j) in
  (flag st 206619 = true \/ LoadDecode.accepted st = true) ->
  dispatched snapshots j i = FetchLine.instruction (at_cycle snapshots j) i.
Theorem reduction start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) prev i ->
  (PhysicalChecker.matching prev st i <-> instruction_path snapshots j i).
Proof.
  intros L prev st i A.
  pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
  destruct j as [|h].
  - destruct A as [_ [R _]].
    destruct L as (m & ins & outs & rs & M & D & O1 & R1 & _ & Q & _).
    discriminate (Retire.unique _ _ _ _ _ R Q).
  - unfold PhysicalChecker.matching,instruction_path,prev,st.
    pose proof (exact_word _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I) as E.
    fold i in E. unfold at_cycle in E. rewrite E. reflexivity.
Qed.
End MatchReplay.
