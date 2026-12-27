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
From Huma Require Import HumaDutStqHistory.
Module StqStaVirtual.
Local Opaque StqUpdate.all.
Definition verified f q :=
  let u:=port_at q in
  route_eq f (virtual u) 32 (VExprCond (ref (sta u)) (slice (sta_payload u) 58 11 32)
    (ref (old q 22))) /\ latch f q u 22 74 32.
Definition tested ns := fold_right (fun n P => verified cache (Z.of_nat n) /\ P) True ns.
Lemma checked : tested (seq 0 64).
Proof. vm_compute. do 64 (split;[repeat constructor|]). exact I. Qed.
Lemma compatible (f g:nat -> nat -> option RV.equation) q :
  (forall p n, f p n = g p n) -> verified f q -> verified g q.
Proof.
  intros E C. unfold verified,latch,member,route_eq in C |- *.
  repeat rewrite E in C. exact C.
Qed.
Lemma valid q : 0 <= q < 64 -> verified (row_at cells) q.
Proof.
  intro Q.
  assert (C : verified cache q).
  { assert (N : In (Z.to_nat q) (seq 0 64)) by (apply in_seq;lia).
    pose proof checked as K. revert N K. generalize (seq 0 64).
    induction l as [|n ns IH];[contradiction|]. intros [E|N] [P R].
    - rewrite E,Z2Nat.id in P by lia. exact P.
    - now apply IH. }
  exact (compatible _ _ _ cached C).
Qed.
Lemma va_next start env snapshots j q :
  DutTrace.legal start env snapshots (S j) -> 0<=q<64 ->
  let st:=fst (snapshots j) in let u:=port_at q in
  current (fst (snapshots (S j))) q 22 =
  (if flag_of st (alloc u) then 0
    else if flag_of st (sta u) then grab st (sta_payload u) 11 32
    else current st q 22) mod 2^32.
Proof.
  intros L Q st u. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  destruct (valid _ Q) as [E W].
  destruct (StqUpdate.valid _ Q)
    as (_ & _ & _ & _ & _ & _ & A & Ax & _ & _ & _ & _ & _ & _ & _ & K & _).
  pose proof (packed_value _ _ H _ Q) as P.
  rewrite (update_reg _ _ _ H U _ _ _ 74 32 _ ltac:(lia) ltac:(lia) ltac:(lia) W K P).
  assert (G : good d st 32 (ref (virtual u))
      (if flag_of st (sta u) then grab st (sta_payload u) 11 32 else current st q 22)).
  { refine (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ E ltac:(lia)
      (StqWrite.flagbit _ _ H _ A) _ (held _ _ H _ _ _ _ 32 ltac:(lia) W)).
    exact (fragment _ _ H _ 58 11 32 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Ax). }
  pose proof (result _ _ H _ _ _ _ E (proj2 G)) as D.
  unfold packed_d,next. fold st u. fold st u in D. rewrite D.
  destruct (flag_of st (alloc u));rewrite cut_split by lia;[reflexivity|apply cut_zero;lia].
Qed.
End StqStaVirtual.
