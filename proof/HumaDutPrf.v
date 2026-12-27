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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
Module Prf.
Import Bus ReadZero PrfPort.
(* Each retirement tag is latched with reset, independently of whether
   its destination is architectural. The data comes from the new PRF. *)
Definition operand i := Tap (Dest.row i) 147 (Some 95) 217 (42+i).
Definition preg prev i := bitSlice (word prev (Dest.row i)) 95 102.
Definition result prev st i := PrfBank.architectural st (preg prev i).
Definition port0 := Port (L 234196 847%nat 874%nat) (L 173786 15%nat 111%nat) (L 173787 15%nat 112%nat) (L 173788 64%nat 63%nat) (L 173789 64%nat 64%nat)
       (L 173790 102%nat 69%nat) (L 173791 106%nat 174%nat) (L 173792 110%nat 471%nat) (L 364044 0%nat 1722%nat) (L 364045 0%nat 1723%nat).
Definition ports := [port0;
  Port (L 234197 847%nat 875%nat) (L 173798 15%nat 113%nat) (L 173800 15%nat 114%nat) (L 173801 64%nat 65%nat) (L 173802 64%nat 66%nat)
       (L 173803 102%nat 70%nat) (L 173804 106%nat 175%nat) (L 173805 110%nat 472%nat) (L 364046 0%nat 1724%nat) (L 364047 0%nat 1725%nat);
  Port (L 234198 847%nat 876%nat) (L 173811 15%nat 115%nat) (L 173812 15%nat 116%nat) (L 173813 64%nat 67%nat) (L 173815 64%nat 68%nat)
       (L 173816 102%nat 71%nat) (L 173817 106%nat 176%nat) (L 173818 110%nat 473%nat) (L 364048 0%nat 1726%nat) (L 364049 0%nat 1727%nat);
  Port (L 234199 847%nat 877%nat) (L 173823 15%nat 117%nat) (L 173824 15%nat 118%nat) (L 173825 64%nat 69%nat) (L 173826 64%nat 70%nat)
       (L 173827 102%nat 72%nat) (L 173829 106%nat 177%nat) (L 173830 110%nat 474%nat) (L 364050 0%nat 1728%nat) (L 364051 0%nat 1729%nat);
  Port (L 234200 847%nat 878%nat) (L 173836 15%nat 119%nat) (L 173837 15%nat 120%nat) (L 173838 64%nat 71%nat) (L 173839 64%nat 72%nat)
       (L 173840 102%nat 73%nat) (L 173841 106%nat 178%nat) (L 173842 110%nat 475%nat) (L 364052 0%nat 1730%nat) (L 364053 0%nat 1731%nat);
  Port (L 234201 847%nat 879%nat) (L 173849 15%nat 121%nat) (L 173850 15%nat 122%nat) (L 173851 64%nat 73%nat) (L 173852 64%nat 74%nat)
       (L 173853 102%nat 74%nat) (L 173854 106%nat 179%nat) (L 173855 110%nat 476%nat) (L 364054 0%nat 1732%nat) (L 364055 0%nat 1733%nat);
  Port (L 234202 847%nat 880%nat) (L 173861 15%nat 123%nat) (L 173862 15%nat 124%nat) (L 173863 64%nat 75%nat) (L 173864 64%nat 76%nat)
       (L 173865 102%nat 75%nat) (L 173866 106%nat 180%nat) (L 173867 110%nat 477%nat) (L 364056 0%nat 1734%nat) (L 364057 0%nat 1735%nat);
  Port (L 234203 847%nat 881%nat) (L 173872 15%nat 125%nat) (L 173873 15%nat 126%nat) (L 173874 64%nat 77%nat) (L 173876 64%nat 78%nat)
       (L 173877 102%nat 76%nat) (L 173878 106%nat 181%nat) (L 173879 110%nat 478%nat) (L 364058 0%nat 1736%nat) (L 364059 0%nat 1737%nat)].
Definition masks := [
  (L 359839 218%nat 685%nat);
  (L 359836 219%nat 69%nat);
  (L 359832 219%nat 474%nat);
  (L 359823 219%nat 881%nat);
  (L 359819 220%nat 304%nat);
  (L 359816 220%nat 715%nat);
  (L 359807 221%nat 152%nat);
  (L 359803 221%nat 569%nat)].
Definition lane i := nth i ports port0.
Definition mask_at i := nth i masks (L 0 0 0).
Definition cert i :=
  proper 7 (operand i) /\
  drives (mask_at i) 7 (keep 7 (tap_expr 7 (operand i))) /\
  saves (tag (lane i)) 7 (mask_at i) /\
  wired (lane i).
Lemma checked i : (i<8)%nat -> cert i.
Proof. do 8 (destruct i; [intros;vm_compute;repeat constructor;discriminate|]). lia. Qed.
Lemma row st i : (i<8)%nat -> source st i rd_data = word st (id (data (lane i))).
Proof. do 8 (destruct i; [intros;reflexivity|]). lia. Qed.
Theorem capture start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  source st i rd_data =
    if word (env j) reset_n_id =? 1 then result prev st i else 0.
Proof.
  intros Legal I prev st. rewrite row by assumption.
  destruct (checked _ I) as (P & M & W & C).
  destruct (DutEdge.at_edge _ _ _ _ Legal) as [a [J U]].
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ Legal)) as [d [H [A B]]].
  destruct (DutInput.at_edge _ _ _ _ Legal) as [f [F [A' B']]].
  assert (R : routed f st).
  { intros k p n T. unfold input_at in T.
    destruct (row_at inputs p n) as [[h w b addr e]|] eqn:E; [|contradiction].
    destruct addr; [contradiction|]. change (h=k) in T. subst k.
    destruct (B' _ _ _ E) as [v [_ X]]. eexists. exact (eq_trans (A' _ _ _ E) X). }
  destruct (B _ _ _ Retire.reset_row) as [z [Z V]].
  destruct (bool1 z Z) as [r ->].
  assert (Reset : rd d prev 2 = value 1 (Z.b2z r)) by exact (eq_trans (A _ _ _ Retire.reset_row) V).
  destruct (good_tap _ _ H 7 _ ltac:(lia) P) as [Q T].
  pose proof (masked_value _ _ H _ 7 _ _ _ M ltac:(lia) Q Reset T) as Tag.
  pose proof (transfer _ _ _ _ _ H F J U _ _ _ _ W (width_of _ _ _ M) ltac:(lia) Tag) as Latched.
  change (sfind reset_n_id (env j) = value 1 (Z.b2z r)) in V.
  change (0 <= preg prev i < 128) in Q.
  change (rd f st (id (tag (lane i))) = value 7 (if r then preg prev i else 0)) in Latched.
  rewrite (access f st F _ (if r then preg prev i else 0) C R ltac:(destruct r;lia) Latched).
  unfold word at 1. rewrite V. destruct r; reflexivity.
Qed.
Theorem on_trace start env snapshots j i :
  DutTrace.legal start env snapshots (S j) ->
  DutTrace.signal (env j) reset_n_id 1 1 -> (i<8)%nat ->
  source (fst (snapshots (S j))) i rd_data =
    result (fst (snapshots j)) (fst (snapshots (S j))) i.
Proof.
  intros Legal [_ Reset] I. rewrite (capture _ _ _ _ _ Legal I).
  unfold word at 1. rewrite Reset. reflexivity.
Qed.
End Prf.
Print Assumptions Prf.on_trace.
