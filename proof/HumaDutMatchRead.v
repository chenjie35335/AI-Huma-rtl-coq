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
From Huma Require Import HumaDutMatchPort HumaDutMatchBank HumaDutStq.
Import MatchPort MatchBank.
Module MatchRead.
Definition ports := [
  Port (L 177050 218 386) (L 177051 224 10) (L 173657 224 9) (L 173658 247 173) (L 173659 250 247) 364010 1706;
  Port (L 177061 218 787) (L 177062 227 10) (L 173670 227 9) (L 173672 247 196) (L 173673 250 264) 364012 1708;
  Port (L 177073 219 171) (L 177074 230 10) (L 173684 230 9) (L 173685 247 219) (L 173686 250 281) 364014 1710;
  Port (L 177084 219 576) (L 177085 233 10) (L 173698 233 9) (L 173699 247 242) (L 173700 250 298) 364016 1712;
  Port (L 177096 219 983) (L 177097 236 10) (L 173712 236 9) (L 173713 247 265) (L 173714 250 315) 364018 1714;
  Port (L 177107 220 406) (L 177108 239 10) (L 173726 239 9) (L 173727 247 288) (L 173728 250 332) 364020 1716;
  Port (L 177117 220 817) (L 177118 242 10) (L 173739 242 9) (L 173741 247 311) (L 173742 250 349) 364022 1718;
  Port (L 177129 221 254) (L 177130 245 10) (L 173753 245 9) (L 173754 247 334) (L 173755 250 366) 364024 1720].
Definition at_slot i := nth i ports (hd (Port (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) 0 0) ports).
Definition certified i := proper 7 (tag i 7) /\ wired i 7 32 vector (at_slot i).
Lemma cert i : (i<8)%nat -> certified i.
Proof. intro I. do 8 (destruct i; [vm_compute; repeat constructor; discriminate|]);lia. Qed.
Lemma port_key st i : (i<8)%nat ->
  Capture.prior st i instruction instruction_in = word st (id (result (at_slot i))).
Proof. intro I. do 8 (destruct i; [reflexivity|]);lia. Qed.
Definition at_index st x := nth (Z.to_nat x) (contents st) 0.
Definition robid st i := addr st i 7.
Lemma read d st i : observed d st -> routed d st -> (i<8)%nat ->
  0 <= robid st i < 128 /\
  Capture.prior st i instruction instruction_in = at_index st (robid st i).
Proof.
  intros H U I. destruct (cert _ I) as [T W].
  pose proof (address d st H _ 7 (or_introl eq_refl) T) as A.
  change (0 <= robid st i < 128) in A. split; [exact A|].
  rewrite (port_key st i I).
  destruct (packed_vector d st H) as [_ [L [z [_ G]]]].
  assert (N : nth_error (contents st) (Z.to_nat (robid st i)) = Some (at_index st (robid st i))).
  { apply nth_error_nth'. lia. }
  destruct (G _ _ N) as [B _].
  pose proof (proj2 (access d st H i 7 32 vector (at_slot i) (at_index st (robid st i)) (or_introl eq_refl) ltac:(lia) T W U B
    (fun Q => shift_bank d st H _ _ _ A Q N))) as E.
  destruct W as (_&_&_&_&R&_).
  change (rd d st (id (result (at_slot i))) = value 32 (at_index st (robid st i))) in E.
  rewrite (proj1 (typed _ _ H _ _ _ _ (width_of _ _ _ R))) in E.
  unfold word. rewrite E. reflexivity.
Qed.
End MatchRead.
