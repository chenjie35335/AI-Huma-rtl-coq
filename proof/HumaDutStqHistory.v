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
Module StqHistory.
Local Opaque StqUpdate.all.
Definition event (put: State -> wires -> option Z) q n st :=
  option_map (fun x => x mod 2^n) (put st (port_at q)).
Definition transition st after q j n put :=
  ff after q j n = update_value (event put q n st) (ff st q j n).
Lemma trans st after q j n m put :
  0 <= n <= m ->
  current after q j = update_value (put st (port_at q)) (current st q j) mod 2^m ->
  transition st after q j n put.
Proof.
  intros B X. unfold transition,event,ff. fold (current after q j) (current st q j).
  assert (M : forall z, z mod 2^m mod 2^n = z mod 2^n).
  { intro z. apply Z.bits_inj. intro i. destruct (Z_lt_ge_dec i n).
    - now rewrite !Z.mod_pow2_bits_low by lia.
    - now rewrite !Z.mod_pow2_bits_high by lia. }
  rewrite X,M.
  destruct (put st (port_at q));reflexivity.
Qed.
Theorem step start env snapshots j q :
  DutTrace.legal start env snapshots (S j) -> 0 <= q < 64 ->
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  transition prev st q 2 32 data_in /\ transition prev st q 12 32 pa_in /\
  transition prev st q 6 2 func_in.
Proof.
  intros T Q prev st. destruct (DutEdge.at_edge _ _ _ _ T) as [d [H U]].
  pose proof (packed_value _ _ H _ Q) as V.
  destruct (StqUpdate.valid _ Q)
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & K & D & A & F).
  destruct (slices prev q (port_at q)) as [X [Y Z]].
  split;[|split].
  - apply (trans _ _ _ _ _ 32);[lia|]. rewrite <- X.
    exact (update_reg _ _ _ H U _ _ _ 10 32 _ ltac:(lia) ltac:(lia) ltac:(lia) D K V).
  - apply (trans _ _ _ _ _ 32);[lia|]. rewrite <- Y.
    exact (update_reg _ _ _ H U _ _ _ 42 32 _ ltac:(lia) ltac:(lia) ltac:(lia) A K V).
  - apply (trans _ _ _ _ _ 3);[lia|]. rewrite <- Z.
    exact (update_reg _ _ _ H U _ _ _ 7 3 _ ltac:(lia) ltac:(lia) ltac:(lia) F K V).
Qed.
(* State j includes the updates from j-1 through 0, newest first.
   No constraint on uninitialized STQ payloads is used. *)
Fixpoint past (snapshots:nat -> IFF) j :=
  match j with O => [] | S n => fst (snapshots n) :: past snapshots n end.
Definition replayed snapshots j q delta n put :=
  latest (event put q n) (fun z => z) (ff (fst (snapshots O)) q delta n) (past snapshots j).
Lemma unfold_step snapshots j q delta n put :
  replayed snapshots (S j) q delta n put =
    update_value (event put q n (fst (snapshots j))) (replayed snapshots j q delta n put).
Proof. reflexivity. Qed.
Theorem on_trace start env snapshots j q :
  DutTrace.legal start env snapshots j -> 0 <= q < 64 ->
  let st := fst (snapshots j) in
  operand st q = replayed snapshots j q 2 32 data_in /\
  pa st q = replayed snapshots j q 12 32 pa_in /\
  func st q = replayed snapshots j q 6 2 func_in.
Proof.
  intros T Q. induction j as [|j IH];[repeat split;reflexivity|].
  destruct (step _ _ _ _ _ T Q) as [D [A F]].
  destruct (IH (DutEdge.previous _ _ _ _ T)) as [V [P W]].
  unfold transition in D,A,F. unfold operand,pa,func in *.
  rewrite !unfold_step,<- V,<- P,<- W. exact (conj D (conj A F)).
Qed.
(* A final-write obligation can be discharged locally at the matching
   STA, STD or translation response, with allocation also a write. *)
Theorem latest_match start env snapshots j q delta n put newer edge older x :
  DutTrace.legal start env snapshots j -> 0 <= q < 64 ->
  ((delta = 2 /\ n = 32 /\ put = data_in) \/
   (delta = 12 /\ n = 32 /\ put = pa_in) \/
   (delta = 6 /\ n = 2 /\ put = func_in)) ->
  past snapshots j = newer ++ edge :: older ->
  Forall (fun st => event put q n st = None) newer ->
  event put q n edge = Some x ->
  ff (fst (snapshots j)) q delta n = x.
Proof.
  intros T Q M P U X. destruct (on_trace _ _ _ _ _ T Q) as [D [A F]].
  assert (H : ff (fst (snapshots j)) q delta n = replayed snapshots j q delta n put).
  { destruct M as [[-> [-> ->]]|[[-> [-> ->]]|[-> [-> ->]]]];assumption. }
  rewrite H. unfold replayed. rewrite P,latest_skip by exact U. cbn [latest]. now rewrite X.
Qed.
End StqHistory.
