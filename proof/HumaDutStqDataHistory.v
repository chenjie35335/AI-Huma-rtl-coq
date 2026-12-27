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
From Huma Require Import HumaDutStqHistory HumaDutStqDataHit HumaDutStqDataSource.
Import StqHistory StqDataHit StqDataSource.
Module StqDataHistory.
Local Opaque StqUpdate.all.
(* Select by ownership before looking at payload values. *)
Definition owns st q e := sd_hit q (rob st q) (phase st q) (send st e).
Definition writer st q :=
  if owns st q ex2 then Some ex2 else if owns st q ex1 then Some ex1
  else if owns st q ex0 then Some ex0 else None.
Lemma choose st q :
  sd_port q (rob st q) (phase st q) (issued st) = option_map (operand st) (writer st q).
Proof.
  unfold sd_port,issued. cbn [fold_left]. unfold select_data,writer,owns.
  destruct (sd_hit q (rob st q) (phase st q) (send st ex2)),
    (sd_hit q (rob st q) (phase st q) (send st ex1)),
    (sd_hit q (rob st q) (phase st q) (send st ex0));reflexivity.
Qed.
Inductive origin := Never | Cleared | Issued (st:State) (e:execution).
Fixpoint latest_source q states :=
  match states with
  | [] => Never
  | st :: rest =>
    if flag_of st (alloc (port_at q)) then Cleared
    else match writer st q with Some e => Issued st e | None => latest_source q rest end
  end.
Definition value_at seed src :=
  match src with Never => seed | Cleared => 0 | Issued st e => operand st e mod 2^32 end.
Definition seed (snapshots:nat -> IFF) q := ff (fst (snapshots O)) q 2 32.
Lemma advance d st q x xs : observed d st -> 0 <= q < 64 ->
  update_value (event data_in q 32 st) (value_at x (latest_source q xs)) =
    value_at x (latest_source q (st::xs)).
Proof.
  intros H Q. unfold event. rewrite (from_execute _ _ H _ Q).
  unfold effect. rewrite choose. cbn [latest_source].
  destruct (flag_of st (alloc (port_at q)));[reflexivity|].
  destruct (writer st q);reflexivity.
Qed.
Theorem source_trace start env snapshots j q :
  DutTrace.legal start env snapshots j -> 0 <= q < 64 ->
  replayed snapshots j q 2 32 data_in = value_at (seed snapshots q) (latest_source q (past snapshots j)).
Proof.
  intros L Q. induction j as [|j IH];[reflexivity|].
  pose proof (DutEdge.previous _ _ _ _ L) as T.
  destruct (Frame.at_edge _ _ _ _ T) as [d H].
  rewrite unfold_step,(IH T). exact (advance _ _ _ _ _ H Q).
Qed.
Definition source_agrees snapshots j q w ref :=
  match latest_source q (past snapshots j) with
  | Never => seed snapshots q mod 2^w = ref mod 2^w
  | Cleared => 0 = ref mod 2^w
  | Issued st e => operand st e mod 2^w = ref mod 2^w
  end.
Lemma truncate x w : 0 <= w <= 32 -> x mod 2^32 mod 2^w = x mod 2^w.
Proof.
  intro W. apply Z.bits_inj. intro j. destruct (Z_lt_ge_dec j w).
  - now rewrite !Z.mod_pow2_bits_low by lia.
  - now rewrite !Z.mod_pow2_bits_high by lia.
Qed.
Theorem agreement start env snapshots j q w ref :
  DutTrace.legal start env snapshots j -> 0 <= q < 64 -> 0 <= w <= 32 ->
  (replayed snapshots j q 2 32 data_in mod 2^w = ref mod 2^w <->
    source_agrees snapshots j q w ref).
Proof.
  intros L Q W. rewrite (source_trace _ _ _ _ _ L Q). unfold source_agrees.
  destruct (latest_source q (past snapshots j));cbn [value_at];[reflexivity| |].
  - rewrite Zmod_0_l by (apply Z.pow_nonzero;lia). reflexivity.
  - rewrite truncate by lia. reflexivity.
Qed.
(* Local rule for ordinary STD. There is no constraint on a losing port,
   a killed request, or a write superseded before the commit in question. *)
Definition quiet q st := flag_of st (alloc (port_at q)) = false /\ writer st q = None.
Lemma last_ordinary snapshots j q w ref newer st older e :
  past snapshots j = newer ++ st :: older ->
  Forall (quiet q) newer -> flag_of st (alloc (port_at q)) = false ->
  writer st q = Some e -> flag_of st (rmw e) = false ->
  word st (id (rs2_id e)) mod 2^w = ref mod 2^w ->
  source_agrees snapshots j q w ref.
Proof.
  intros P N F S M V. unfold source_agrees. rewrite P.
  assert (L : latest_source q (newer ++ st :: older) = Issued st e).
  { clear P. induction N as [|x xs [A W] N IH];cbn [app latest_source].
    - now rewrite F,S.
    - now rewrite A,W. }
  rewrite L. unfold operand. now rewrite M.
Qed.
End StqDataHistory.
