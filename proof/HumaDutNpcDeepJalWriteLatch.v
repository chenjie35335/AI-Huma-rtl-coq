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
From Huma Require Import HumaDutStqPack HumaDutLoadCore.
Import StqPack.
From Huma Require Import HumaDutMatchPort HumaDutPclenBank HumaDutNpc HumaDutMatchFtqRead HumaDutStq.
Import MatchPort PclenBank MatchFtqRead.
From Huma Require Import HumaDutPclenRead HumaDutStqUpdate HumaDutMatchFtqLatch.
From Huma Require Import HumaDutMatchFtqLogic HumaDutMatchFtqMask HumaDutLoadAddress HumaDutPclenLatch.
Import LoadLogic MatchFtqBus.
From Huma Require Import HumaDutMatchFtqEdge HumaDutPclenMask HumaDutPclenBus.
Import MatchFtqMask MatchFtqEdge PclenRead PclenLatch PclenBus.
From Huma Require Import HumaDutNpcDeepJalDirection HumaDutNpcDeepJalTarget.
Module NpcDeepJalWriteDirection.
Local Opaque array ids.
Import NpcDeepJalDirection.
Definition row st q:=word st (NpcDeepJalDirection.key q) mod 2^8.
Definition index q := Z.to_nat (NpcDeepJalDirection.key q - 254732).
Definition source q := Tap (NpcDeepJalDirection.key q) 8 None 862 (index q).
Definition update q := Tap 332180 512 (Some (start q)) 364 1.
Definition target q := Some (RV.Eqn (NpcDeepJalDirection.key q) 8 true None
  (RV.resize 8 (tap_expr 8 (update q)))).
Definition actual q := row_at cells 862 (index q).
Definition table (f:Z->option RV.equation) := map (fun n => f (Z.of_nat n)) (seq 0 64).
Lemma checked q : 0<=q<64 -> Capture.ff 8 (source q) (update q).
Proof.
  intro Q. assert (A: table actual = table target).
  { transitivity (table (fun z => nth_error (bank 862) (index z))).
    - unfold table. apply map_ext. intro i. unfold actual,bank,row_at.
      destruct (nth_error cells 862) as [s|];[destruct (RV.decode s)|];try reflexivity;
      destruct (index (Z.of_nat i)); reflexivity.
    - vm_compute. reflexivity. }
  apply (f_equal (fun xs => nth_error xs (Z.to_nat q))) in A. cbv beta in A.
  unfold table in A. rewrite !nth_error_map,!nth_error_seq,(proj2 (Nat.ltb_lt (Z.to_nat q) 64) ltac:(lia)) in A.
  cbn [option_map Nat.add] in A. rewrite Z2Nat.id in A by lia. apply MatchFtqLatch.Some_inj in A.
  unfold Capture.ff. split;[exact eq_refl|]. split;[lia|]. split;[|exact A].
  change (proper 8 (update q)). unfold proper,update. cbn [Bus.size Bus.key offset Bus.page Bus.index].
  split;[vm_compute;auto|]. unfold start. lia.
Qed.
Definition extract x q := bitSlice x (start q) (start q+8).
Theorem latch seed env snapshots j q :
  DutTrace.legal seed env snapshots (S j) -> 0<=q<64 ->
  row (fst (snapshots (S j))) q = extract (word (fst (snapshots j)) 332180) q.
Proof.
  intros L Q. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  pose proof (Capture.capture _ _ _ H U _ _ _ (checked q Q)) as E.
  change (word (fst (snapshots (S j))) (NpcDeepJalDirection.key q) = pick (fst (snapshots j)) 8 (update q)) in E.
  unfold row. rewrite E,Z.mod_small;[reflexivity|].
  exact (proj1 (good_tap d _ H 8 (update q) ltac:(lia) (proj1 (proj2 (proj2 (checked q Q)))))).
Qed.
End NpcDeepJalWriteDirection.

Module NpcDeepJalWriteTarget.
Local Opaque array ids.
Import NpcDeepJalTarget.
Definition row st q:=word st (NpcDeepJalTarget.key q) mod 2^32.
Definition index q := Z.to_nat (NpcDeepJalTarget.key q - 254732).
Definition source q := Tap (NpcDeepJalTarget.key q) 32 None 862 (index q).
Definition update q := Tap 332178 2048 (Some (start q)) 378 395.
Definition target q := Some (RV.Eqn (NpcDeepJalTarget.key q) 32 true None
  (RV.resize 32 (tap_expr 32 (update q)))).
Definition actual q := row_at cells 862 (index q).
Definition table (f:Z->option RV.equation) := map (fun n => f (Z.of_nat n)) (seq 0 64).
Lemma checked q : 0<=q<64 -> Capture.ff 32 (source q) (update q).
Proof.
  intro Q. assert (A: table actual = table target).
  { transitivity (table (fun z => nth_error (bank 862) (index z))).
    - unfold table. apply map_ext. intro i. unfold actual,bank,row_at.
      destruct (nth_error cells 862) as [s|];[destruct (RV.decode s)|];try reflexivity;
      destruct (index (Z.of_nat i)); reflexivity.
    - vm_compute. reflexivity. }
  apply (f_equal (fun xs => nth_error xs (Z.to_nat q))) in A. cbv beta in A.
  unfold table in A. rewrite !nth_error_map,!nth_error_seq,(proj2 (Nat.ltb_lt (Z.to_nat q) 64) ltac:(lia)) in A.
  cbn [option_map Nat.add] in A. rewrite Z2Nat.id in A by lia. apply MatchFtqLatch.Some_inj in A.
  unfold Capture.ff. split;[exact eq_refl|]. split;[lia|]. split;[|exact A].
  change (proper 32 (update q)). unfold proper,update. cbn [Bus.size Bus.key offset Bus.page Bus.index].
  split;[vm_compute;auto|]. unfold start. lia.
Qed.
Definition extract x q := bitSlice x (start q) (start q+32).
Theorem latch seed env snapshots j q :
  DutTrace.legal seed env snapshots (S j) -> 0<=q<64 ->
  row (fst (snapshots (S j))) q = extract (word (fst (snapshots j)) 332178) q.
Proof.
  intros L Q. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  pose proof (Capture.capture _ _ _ H U _ _ _ (checked q Q)) as E.
  change (word (fst (snapshots (S j))) (NpcDeepJalTarget.key q) = pick (fst (snapshots j)) 32 (update q)) in E.
  unfold row. rewrite E,Z.mod_small;[reflexivity|].
  exact (proj1 (good_tap d _ H 32 (update q) ltac:(lia) (proj1 (proj2 (proj2 (checked q Q)))))).
Qed.
End NpcDeepJalWriteTarget.
