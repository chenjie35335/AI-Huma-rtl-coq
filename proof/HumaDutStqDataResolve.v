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
From Huma Require Import HumaDutStqDataHistory HumaDutStqDataSource HumaDutStqDataStage
 HumaDutStqDataReg HumaDutStqDataSelect HumaDutStqDataIssue HumaDutStqDataProducer HumaDutRetire.
Import StqDataHistory StqDataSource StqDataStage StqDataSelect StqDataIssue.
Module StqDataResolve.
(* A held rs2 creates no new obligation. Only the most recent issue or
   reset determines the requested byte lanes at the winning STD. *)
Fixpoint reads (env:nat -> State) (snapshots:nat -> IFF) k s w ref :=
  match k with
  | O => StqDataReg.prior (fst (snapshots O)) (lane s) mod 2^w = ref mod 2^w
  | S j => if LoadLogic.flag (env j) 2 then
      if flag_of (fst (snapshots j)) (advance (lane s))
      then StqDataProducer.result snapshots j s mod 2^w = ref mod 2^w
      else reads env snapshots j s w ref
    else 0 = ref mod 2^w
  end.
Definition sample env (snapshots:nat -> IFF) k s w ref :=
  let st := fst (snapshots k) in let e := tag (lane s) in
  if flag_of st (rmw e) then word st (id (result_id e)) mod 2^w = ref mod 2^w
  else reads env snapshots k s w ref.
Fixpoint agrees env (snapshots:nat -> IFF) j q w ref :=
  match j with
  | O => seed snapshots q mod 2^w = ref mod 2^w
  | S k =>
    let st := fst (snapshots k) in
    if flag_of st (alloc (port_at q)) then 0 = ref mod 2^w
    else match selected_port st q with
    | Some s => sample env snapshots k s w ref
    | None => agrees env snapshots k q w ref end
  end.
Lemma reset start env snapshots k :
  DutTrace.legal start env snapshots k -> LoadLogic.flag (env k) 2 = true ->
  DutTrace.signal (env k) reset_n_id 1 1.
Proof.
  intros L F. destruct (DutInput.at_edge _ _ _ _ L) as [d [_ [_ D]]].
  destruct (D _ _ _ Retire.reset_row) as [x [B T]].
  change (sfind 2 (env k) = value 1 x) in T. unfold LoadLogic.flag,word in F. rewrite T in F.
  change ((x =? 1) = true) in F. apply Z.eqb_eq in F. subst. exact (conj B T).
Qed.
Theorem at_issue start env snapshots k s w ref :
  DutTrace.legal start env snapshots k -> supported s -> 0 <= w <= 32 ->
  (reads env snapshots k s w ref <-> issued_rs2 env snapshots k s mod 2^w = ref mod 2^w).
Proof.
  intros L C W. induction k as [|j IH];[reflexivity|].
  pose proof (DutEdge.previous _ _ _ _ L) as T.
  cbn [reads issued_rs2]. destruct (LoadLogic.flag (env j) 2) eqn:R.
  - destruct (flag_of (fst (snapshots j)) (advance (lane s)));rewrite truncate by lia.
    + rewrite (StqDataProducer.producer _ _ _ _ _ L C (reset _ _ _ _ T R)). reflexivity.
    + exact (IH T).
  - rewrite Zmod_0_l by (apply Z.pow_nonzero;lia). reflexivity.
Qed.
Theorem equivalent start env snapshots j q w ref :
  DutTrace.legal start env snapshots j -> 0 <= w <= 32 ->
  (agrees env snapshots j q w ref <-> StqDataIssue.agrees env snapshots j q w ref).
Proof.
  intros L W. induction j as [|k IH];[reflexivity|].
  pose proof (DutEdge.previous _ _ _ _ L) as T. cbn [agrees StqDataIssue.agrees].
  destruct (flag_of (fst (snapshots k)) (alloc (port_at q)));[reflexivity|].
  destruct (selected_port (fst (snapshots k)) q) as [s|] eqn:E;[|exact (IH T)].
  unfold sample,actual. destruct (flag_of (fst (snapshots k)) (rmw (tag (lane s)))).
  - reflexivity.
  - exact (at_issue _ _ _ _ _ _ _ T (proj2 (matched _ _) _ E) W).
Qed.
End StqDataResolve.
