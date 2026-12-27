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
 HumaDutStqDataReg HumaDutStqDataExec0 HumaDutStqDataExec1 HumaDutStqDataExec2
 HumaDutStqDataPrf HumaDutStqDataSelect HumaDutStqHistory.
Import StqDataHistory StqDataSource StqDataStage StqDataSelect StqHistory.
Module StqDataIssue.
Definition supported s := In s [s0;s1;s2].
Lemma checked s : supported s ->
  StqDataStage.cert (lane s) /\ StqDataPrf.verified (rf s) /\ StqDataSelect.cert s.
Proof.
  destruct StqDataPrf.checked as [P0 [P1 P2]]. destruct StqDataSelect.checked as [S0 [S1 S2]].
  intros [<- | [<- | [<- | []]]].
  - exact (conj checked_exec0 (conj P0 S0)).
  - exact (conj checked_exec1 (conj P1 S1)).
  - exact (conj checked_exec2 (conj P2 S2)).
Qed.
(* Read only the last issue cycle for this execution stage. A held value
   survives until a new issue or a synchronous reset. *)
Fixpoint issued_rs2 (env:nat -> State) (snapshots:nat -> IFF) k s :=
  match k with
  | O => StqDataReg.prior (fst (snapshots O)) (lane s)
  | S j =>
    let prev := fst (snapshots j) in
    if LoadLogic.flag (env j) 2 then
      if flag_of prev (advance (lane s)) then selected prev s mod 2^32
      else issued_rs2 env snapshots j s mod 2^32
    else 0
  end.
Theorem rs2_trace start env snapshots k s :
  DutTrace.legal start env snapshots k -> supported s ->
  StqDataReg.prior (fst (snapshots k)) (lane s) = issued_rs2 env snapshots k s.
Proof.
  intros L K. destruct (checked _ K) as [G [B C]].
  induction k as [|j IH];[reflexivity|]. pose proof (DutEdge.previous _ _ _ _ L) as T.
  destruct (Stq.on_trace _ _ _ _ T) as [d [H U]].
  rewrite (StqDataReg.step _ _ _ _ _ L G). unfold StqDataReg.next_value.
  rewrite (IH T),(select_value _ _ H U _ C B). reflexivity.
Qed.
Definition selected_port st q :=
  if owns st q ex2 then Some s2 else if owns st q ex1 then Some s1
  else if owns st q ex0 then Some s0 else None.
Lemma matched st q :
  writer st q = option_map (fun s => tag (lane s)) (selected_port st q) /\
  forall s, selected_port st q = Some s -> supported s.
Proof.
  unfold writer,selected_port,supported.
  destruct (owns st q ex2),(owns st q ex1),(owns st q ex0);split;try reflexivity;
    intros s E;inversion E;subst;cbn [In];tauto.
Qed.
Definition actual env (snapshots:nat -> IFF) k s :=
  let st := fst (snapshots k) in let e := tag (lane s) in
  if flag_of st (rmw e) then word st (id (result_id e)) else issued_rs2 env snapshots k s.
Lemma operand_trace start env snapshots k s :
  DutTrace.legal start env snapshots k -> supported s ->
  StqDataSource.operand (fst (snapshots k)) (tag (lane s)) = actual env snapshots k s.
Proof.
  intros L C. unfold actual. rewrite <- (rs2_trace _ _ _ _ _ L C). reflexivity.
Qed.
(* Earlier losing or overwritten ports impose no rs2 obligation. *)
Fixpoint agrees env (snapshots:nat -> IFF) j q w ref :=
  match j with
  | O => seed snapshots q mod 2^w = ref mod 2^w
  | S k =>
    let st := fst (snapshots k) in
    if flag_of st (alloc (port_at q)) then 0 = ref mod 2^w
    else match selected_port st q with
    | Some s => actual env snapshots k s mod 2^w = ref mod 2^w
    | None => agrees env snapshots k q w ref end
  end.
Theorem equivalent start env snapshots j q w ref :
  DutTrace.legal start env snapshots j ->
  (agrees env snapshots j q w ref <-> source_agrees snapshots j q w ref).
Proof.
  intro L. induction j as [|k IH];[reflexivity|].
  pose proof (DutEdge.previous _ _ _ _ L) as T.
  specialize (IH T). unfold source_agrees in *. cbn [past latest_source agrees].
  set (st:=fst (snapshots k)).
  destruct (flag_of st (alloc (port_at q)));[reflexivity|].
  destruct (matched st q) as [M P]. rewrite M.
  destruct (selected_port st q) as [s|] eqn:E;[|exact IH].
  cbn [option_map]. rewrite <- (operand_trace _ _ _ _ _ T (P _ eq_refl)). reflexivity.
Qed.
End StqDataIssue.
