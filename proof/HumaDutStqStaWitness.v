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
From Huma Require Import HumaDutStqStaResult HumaDutStqStaReference HumaDutStqStaReg
  HumaDutLoadDecode HumaDutLoadAddress HumaDutLoadHistory HumaDutSeqCompare HumaDutStqProtocol.
Import StqStaStage StqStaReg.
Module StqStaWitness.
(* Only the last unflushed issue of the winning lane has to carry the
   field of interest. No assumptions concern older, overwritten data. *)
Fixpoint carries (env:nat->State) (snapshots:nat->IFF) j p f v :=
  match j with
  | O => False
  | S k => LoadLogic.flag (env k) 2 = true /\
    if flag_of (fst (snapshots k)) (advance p)
    then sent (fst (snapshots k)) p f = v else carries env snapshots k p f v
  end.
Lemma carried env snapshots j p f v :
  0<=v<2^(width f) -> carries env snapshots j p f v ->
  replay env snapshots j p f = v.
Proof.
  intro V. induction j as [|k IH];[contradiction|].
  cbn [replay carries]. intros [R K]. rewrite R.
  destruct (flag_of _ _);[exact K|now rewrite (IH K),Z.mod_small by assumption].
Qed.
Fixpoint latest env (snapshots:nat->IFF) j q (accept:nat -> StqStaStage.port -> Prop) :=
  match j with
  | O => False
  | S k => flag_of (fst (snapshots k)) (alloc (port_at q)) = false /\
    match winner env snapshots k q with
    | Some p => accept k p
    | None => latest env snapshots k q accept
    end
  end.
Definition width_path env snapshots j q x :=
  latest env snapshots j q (fun k p => carries env snapshots k p size (LoadHistory.funct3 x)).
Theorem size_ok env snapshots j q x :
  StqProtocol.stores (LoadHistory.key x) = true -> width_path env snapshots j q x ->
  HumaStore.width (StqStaHistory.func env snapshots j q) = StqProtocol.bits (LoadHistory.key x).
Proof.
  intro S. unfold width_path,StqStaHistory.func.
  induction j as [|k IH];[contradiction|].
  cbn [StqStaHistory.follow latest]. intros [A K]. unfold StqStaHistory.mode at 1.
  rewrite A. destruct (winner env snapshots k q) as [p|];[|exact (IH K)].
  cbn [option_map update_value]. assert (G:0<=LoadHistory.funct3 x<2^3).
  { unfold LoadHistory.funct3. rewrite bitSlice_alt by lia. unfold bitSlice'. apply Z.mod_pos_bound;lia. }
  rewrite (carried _ _ _ _ size _ G K). exact (StqStaReference.width _ S).
Qed.
Definition issued env snapshots j p st :=
  carries env snapshots j p base (SeqCompare.a st) /\
  carries env snapshots j p disp (word st 21386).
Definition stored env snapshots j q st := latest env snapshots j q
  (fun k p => issued env snapshots k p st).
Definition request_path env (snapshots:nat->IFF) j a st :=
  let old:=fst (snapshots j) in
  if flag_of old (defer a) then stored env snapshots j (StqStaDeferred.index old) st
  else if flag_of old (branch2 a) then issued env snapshots j p2 st
  else if flag_of old (branch1 a) then issued env snapshots j p1 st
  else low a && (grab old StqStaRequest.valid 0 1 =? 1) = true /\ issued env snapshots j p0 st.
Fixpoint bare_path env (snapshots:nat->IFF) j q st :=
  match j with
  | O => False
  | S k => let old:=fst (snapshots k) in
    flag_of old (alloc (port_at q)) = false /\
    match StqStaResult.grant old q with
    | Some a => if flag_of old (success (resp (tr a)))
        then StqStaResult.direct old = true /\ request_path env snapshots k a st
        else winner env snapshots k q = None /\ bare_path env snapshots k q st
    | None => winner env snapshots k q = None /\ bare_path env snapshots k q st
    end
  end.
Section Witness.
Variables d st:State.
Hypothesis H:observed d st.
Lemma issued_ok env snapshots j p :
  issued env snapshots j p st -> va env snapshots j p = StqStaReference.sum st.
Proof.
  intros [A B].
  pose proof (proj1 (full _ _ H (Pin 215200 826 228) 32 ltac:(lia) ltac:(vm_compute;auto))) as X.
  pose proof (proj1 (full _ _ H (Pin 21386 465 217) 32 ltac:(lia) ltac:(vm_compute;auto))) as Y.
  unfold va. now rewrite (carried _ _ _ _ base _ X A),(carried _ _ _ _ disp _ Y B).
Qed.
Lemma stored_ok env snapshots j q :
  stored env snapshots j q st -> StqStaHistory.addr env snapshots j q = StqStaReference.sum st.
Proof.
  unfold stored,StqStaHistory.addr. induction j as [|k IH];[contradiction|].
  cbn [StqStaHistory.follow latest]. intros [A K]. unfold StqStaHistory.virtual at 1.
  rewrite A. destruct (winner env snapshots k q) as [p|];[|exact (IH K)].
  cbn [option_map update_value]. rewrite (issued_ok _ _ _ _ K).
  unfold StqStaReference.sum. now rewrite Z.mod_mod by lia.
Qed.
Lemma request_ok env snapshots j a :
  request_path env snapshots j a st -> request_at env snapshots j a = StqStaReference.sum st.
Proof.
  unfold request_path,request_at,choose. cbv zeta.
  destruct (flag_of _ (defer a));[apply stored_ok|].
  destruct (flag_of _ (branch2 a));[apply issued_ok|].
  destruct (flag_of _ (branch1 a));[apply issued_ok|].
  intros [E K]. rewrite E. exact (issued_ok _ _ _ _ K).
Qed.
Lemma bare_ok env snapshots j q :
  bare_path env snapshots j q st -> StqStaResult.pa env snapshots j q = StqStaReference.sum st.
Proof.
  unfold StqStaResult.pa. induction j as [|k IH];[contradiction|].
  cbn [StqStaHistory.follow bare_path]. intros [A K].
  unfold StqStaResult.put at 1. rewrite A. unfold StqStaResult.returned at 1.
  destruct (StqStaResult.grant _ _) as [a|].
  - destruct (flag_of _ (success _)).
    + destruct K as [V Y]. rewrite V,(request_ok _ _ _ _ Y). cbn [option_map update_value].
      unfold StqStaReference.sum. now rewrite !Z.mod_mod by lia.
    + destruct K as [V Y]. rewrite V. exact (IH Y).
  - destruct K as [V Y]. rewrite V. exact (IH Y).
Qed.
End Witness.
Theorem physical start env snapshots j q :
  DutTrace.legal start env snapshots (S j) ->
  let st:=fst (snapshots (S j)) in
  PhysicalGuard.active st -> LoadDecode.accepted st = true -> LoadDecode.store st = true ->
  LoadLogic.flag st 99402 = false -> bare_path env snapshots j q st ->
  StqStaHistory.pa env snapshots j q = LoadAddress.address st.
Proof.
  intros L st A E S M K. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  rewrite (StqStaResult.exact_pa _ _ _ _ _ (DutEdge.previous _ _ _ _ L)).
  unfold LoadAddress.address. rewrite M. exact (eq_trans (bare_ok _ _ H _ _ _ _ K)
    (eq_sym (StqStaReference.effective _ _ H A E S))).
Qed.
End StqStaWitness.
