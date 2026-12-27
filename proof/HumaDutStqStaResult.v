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
From Huma Require Import HumaDutStqDataRows HumaDutStqDataStage HumaDutStqStaRows
  HumaDutStqStaStage HumaDutStqStaMux HumaDutStqStaFields HumaDutStqStaHistory
  HumaDutStqStaBare HumaDutStqStaDeferred HumaDutStqStaTrRows HumaDutStqStaTrMux.
Import StqDataRows StqStaRows StqStaStage StqStaReplay StqStaBare StqStaDeferred.
From Huma Require Import HumaDutStqStaRequest.
Import StqStaTrRows StqStaRequest.
Module StqStaResult.
Definition satp := Pin 235481 848 840.
Definition mode := Pin 93916 8 903.
Definition machine := Pin 93917 32 433.
Definition disabled := Pin 93918 8 930.
Definition direct st := (word st (id mode) =? 3) || negb (grab st satp 31 1 =? 1).
Lemma control :
  at_pin satp 32 /\ at_pin mode 2 /\
  drives machine 1 (VExprBinOp VBinEq (ref mode) (RV.lit 2 3)) /\
  drives disabled 1 (VExprUniOp VUniNot (slice satp 32 31 1)) /\
  drives bare 1 (VExprBinOp VBinLOr (ref machine) (ref disabled)).
Proof. vm_compute. repeat constructor. Qed.
Lemma bare_eq d st : observed d st -> flag_of st bare = direct st.
Proof.
  intro H. destruct control as (P & Q & R & S & T).
  destruct (full _ _ H mode 2 ltac:(lia) Q) as [N V].
  assert (M:rd d st (id machine) = value 1 (Z.b2z (word st (id mode) =? 3))).
  { apply (compute _ _ H _ _ _ _ _ _ R).
    unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in V. rewrite V.
    change (0<=word st (id mode)<4) in N.
    assert (word st (id mode)=0 \/ word st (id mode)=1 \/ word st (id mode)=2 \/ word st (id mode)=3)
      as [-> | [-> | [-> | ->]]] by lia;reflexivity. }
  destruct (fragment _ _ H satp 32 31 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) P) as [W Y].
  assert (E:grab st satp 31 1 = Z.b2z (grab st satp 31 1 =? 1)).
  { change (0<=grab st satp 31 1<2) in W. destruct (grab st satp 31 1 =? 1) eqn:B.
    - apply Z.eqb_eq in B. exact B.
    - apply Z.eqb_neq in B. change (grab st satp 31 1 = 0). lia. }
  rewrite E in Y. pose proof (neg _ _ H _ _ _ S Y) as D.
  assert (U:rd d st (id bare) = value 1 (Z.b2z (direct st))).
  { apply (compute _ _ H _ _ _ _ _ _ T).
    unfold ev,RV.resize,RV.cast,ref,node. cbn [evalExpr]. unfold PhysicalGuard.read,rd in D.
    unfold rd in M. rewrite M,D. unfold direct.
    destruct (word st (id mode) =? 3),(grab st satp 31 1 =? 1);reflexivity. }
  unfold flag_of,LoadLogic.flag. rewrite (result _ _ H _ _ _ _ T U).
  destruct (direct st);reflexivity.
Qed.
Definition grant st q :=
  let t:=StqStaTrRows.gates q in
  if flag_of st (h2 t) then Some a2 else if flag_of st (h1 t) then Some a1
  else if flag_of st (h0 t) then Some a0 else None.
Definition returned env (snapshots:nat->IFF) k q :=
  let st:=fst (snapshots k) in
  match grant st q with
  | Some a => if flag_of st (success (resp (tr a)))
    then Some ((if direct st then request_at env snapshots k a
                else word st (id (StqStaBare.translated (tr a)))) mod 2^32)
    else None
  | None => None
  end.
Lemma response start env snapshots k q :
  DutTrace.legal start env snapshots k ->
  StqStaTrMux.translated (fst (snapshots k)) q = returned env snapshots k q.
Proof.
  intro L. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  rewrite (exact_reply _ _ q H). unfold transfer,returned.
  set (st:=fst (snapshots k)) in *.
  assert (E:StqStaBare.selected st q = option_map tr (grant st q)).
  { unfold StqStaBare.selected,grant. destruct (flag_of st (h2 (StqStaTrRows.gates q))),
    (flag_of st (h1 (StqStaTrRows.gates q))),(flag_of st (h0 (StqStaTrRows.gates q)));reflexivity. }
  rewrite E. destruct (grant st q) as [a|] eqn:Y;[|reflexivity].
  assert (C:StqStaRequest.cert a).
  { destruct StqStaRequest.checked as (_ & _ & _ & _ & _ & _ & A & B & C).
    unfold grant in Y. destruct (flag_of st (h2 (StqStaTrRows.gates q))),
      (flag_of st (h1 (StqStaTrRows.gates q))),(flag_of st (h0 (StqStaTrRows.gates q)));
      try discriminate; injection Y as <-;assumption. }
  cbn [option_map]. unfold result_at. rewrite (bare_eq _ _ H),<-(StqStaRequest.on_trace _ _ _ _ _ L C).
  reflexivity.
Qed.
Definition put env (snapshots:nat->IFF) k q :=
  if flag_of (fst (snapshots k)) (alloc (port_at q)) then Some 0
  else match returned env snapshots k q with
       | Some a => Some a
       | None => match winner env snapshots k q with Some _ => Some 0 | None => None end
       end.
Definition pa env snapshots j q :=
  StqStaHistory.follow snapshots j q 12 32 (fun k => put env snapshots k q).
Theorem exact_pa start env snapshots j q :
  DutTrace.legal start env snapshots j ->
  StqStaHistory.pa env snapshots j q = pa env snapshots j q.
Proof.
  intro L. induction j as [|j IH];[reflexivity|].
  pose proof (DutEdge.previous _ _ _ _ L) as P.
  unfold StqStaHistory.pa,pa in *. cbn [StqStaHistory.follow]. rewrite (IH P).
  unfold StqStaHistory.physical,put. rewrite (response _ _ _ _ q P). reflexivity.
Qed.
End StqStaResult.
