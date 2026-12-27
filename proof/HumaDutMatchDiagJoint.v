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
From Huma Require Import HumaDutMatchFtqPorts HumaDutMatchFtqRead HumaDutMatchFtq
  HumaDutMatchFtqView HumaDutMatchPort HumaDutStqPack HumaDutStq HumaDutMatchFtqLogic
  HumaDutMatchDiag HumaDutPtwNextHit HumaDutTvec.
Import MatchFtqPorts MatchFtqRead MatchDiag.
From Huma Require Import HumaDutMatchDiagLive HumaDutMatchDiagVa HumaDutMatchDiagField HumaDutMatchDiagTrace.
Import MatchDiagLive MatchDiagVa MatchDiagTrace MatchDiagField.
Module MatchDiagJoint.
Local Opaque MatchFtq.array.
Definition selected snapshots j i :=
  history snapshots j (ftq (fst (snapshots j)) i).
Definition active env (j:nat) st i :=
  DutTrace.signal (env j) reset_n_id 1 1 /\ EdgeRetire.rob_valid st i=1.
Lemma enable start env snapshots j i :
  DutTrace.legal start env snapshots j ->
  let st:=fst (snapshots j) in
  (valid st i <-> active env j st i).
Proof.
  intros L st. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [A D]]].
  destruct (D _ _ _ Retire.reset_row) as [z [B Z]].
  change (0<=z<2) in B. change (sfind 2 (env j) = value 1 z) in Z.
  assert (T : exists b, z=Z.b2z b).
  { assert (z=0 \/ z=1) as [-> | ->] by lia;[exists false|exists true];reflexivity. }
  destruct T as [b ->]. assert (R:DutTrace.signal (env j) reset_n_id 1 (Z.b2z b)) by exact (conj B Z).
  destruct (PhysicalPc.get _ _ H 58583 8 296 549 ltac:(vm_compute;auto)) as [U V].
  pose proof (EdgeRetire.masked_value _ _ b _ H (eq_trans (A _ _ _ Retire.reset_row) Z) U V) as W.
  rewrite (proj1 (typed _ _ H 298 1056 173650 8 ltac:(vm_compute;auto))) in W.
  assert (Y : word st 173650 = if b then word st 58583 else 0).
  { unfold st,word at 1. rewrite W. destruct b;reflexivity. }
  unfold valid,active,EdgeRetire.rob_valid,pick,gate. cbn [Bus.offset key]. rewrite Y.
  destruct b.
  - change (DutTrace.signal (env j) reset_n_id 1 1) in R. tauto.
  - split;[intro Bad;unfold bitSlice in Bad;rewrite Z.shiftr_0_l,Z.land_0_l in Bad;discriminate|].
    intros [E _]. pose proof (Retire.unique _ _ _ _ _ R E). discriminate.
Qed.
Lemma select start env snapshots j i f :
  DutTrace.legal start env snapshots j -> (i<8)%nat ->
  pick (fst (snapshots j)) (bits f) (MatchDiag.field i (pos f)) = view (selected snapshots j i) f.
Proof.
  intros L I. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
  destruct (MatchFtqPorts.cert _ I) as [T [J W]].
  pose proof (MatchPort.address d _ H _ 6 (or_intror eq_refl) T) as Q.
  set (st:=fst (snapshots j)) in *. change (0<=ftq st i<64) in Q.
  assert (B:0<=MatchFtq.item st (ftq st i)<2^447) by (apply Z.mod_pos_bound;lia).
  pose proof (MatchPort.access d _ H i 6 447 (StqPack.expr MatchFtq.array) (at_slot i) (MatchFtq.item st (ftq st i))
    (or_intror eq_refl) ltac:(lia) T W U B
    (fun A => MatchFtqView.array_shift d st H _ _ Q A)) as E.
  unfold selected. rewrite <- (replay _ _ _ _ _ _ L Q).
  unfold pick,MatchDiag.field. cbn [Bus.offset key]. rewrite (MatchFtqBus.same _ _ _ _ _ E). reflexivity.
Qed.
Lemma upper x : bitSlice x 421 447 = high (bitSlice x 415 447).
Proof.
  unfold high. rewrite !bitSlice_alt by lia. unfold bitSlice'.
  replace (447-421) with 26 by lia. replace (32-6) with 26 by lia.
  rewrite <- !Z.shiftr_div_pow2 by lia. apply Z.bits_inj. intro t.
  destruct (Z_lt_ge_dec t 0);[now rewrite !Z.testbit_neg_r by lia|].
  destruct (Z_lt_ge_dec t 26);[|now rewrite !Z.mod_pow2_bits_high by lia].
  rewrite !Z.mod_pow2_bits_low,!Z.shiftr_spec,Z.mod_pow2_bits_low,Z.shiftr_spec by lia.
  f_equal. lia.
Qed.
Definition pc_for x l := (view x Va + l*4) mod 2^32.
Definition checks g st i n :=
  let l:=lane st i in
  let v:=pc_for g l in
  match n with
  | O => lane_bit (view g Valid) l=1
  | 1%nat => v=expected st i
  | 2%nat => high v=high (view g Va)
  | _ => view g Fault=rob_fault st i
  end.
Theorem reduction start env snapshots j i n :
  DutTrace.legal start env snapshots j -> (i<8)%nat -> (n<4)%nat ->
  let st:=fst (snapshots j) in
  (DutTrace.guarded st (report i n) <->
    (active env j st i -> checks (selected snapshots j i) st i n)).
Proof.
  intros L I N st. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
  fold st in H. assert (V : start_va st i = view (selected snapshots j i) Va) by exact (select _ _ _ _ _ Va L I).
  assert (A : address st i = pc_for (selected snapshots j i) (lane st i)) by
    (unfold address,pc_for;rewrite V;reflexivity).
  assert (G:valid st i <-> active env j st i) by exact (enable _ _ _ _ _ L).
  destruct n as [|[|[|[|n]]]];[| | | |lia].
  - assert (B:MatchDiagLive.lanes st i = view (selected snapshots j i) Valid) by
      exact (select _ _ _ _ _ Valid L I).
    rewrite (live_iff _ _ H _ I),B,G. reflexivity.
  - rewrite (pc_iff _ _ H _ I),A,G. reflexivity.
  - assert (B:pick st 26 (MatchDiag.field i 421) = high (start_va st i)) by apply upper.
    rewrite (line_iff _ _ H _ I),B,V,A,G. reflexivity.
  - assert (B:fault_bit st i = view (selected snapshots j i) Fault) by exact (select _ _ _ _ _ Fault L I).
    rewrite (fault_iff _ _ H _ I),B,G. reflexivity.
Qed.
End MatchDiagJoint.
