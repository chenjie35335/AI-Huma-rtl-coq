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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPc.
From Huma Require Import HumaDutTrapLogic.
From Huma Require Import HumaDutTrapLogic HumaDutTrapPriority HumaDutCapture
  HumaDutFenceBank HumaDutFence HumaDutEdge HumaDutPriority.
From Huma Require Import HumaDutFenceNextControl HumaDutWbBase HumaDutInput.
From Huma Require Import HumaDutFenceNextOrder HumaDutFenceNextDecode.
From Huma Require Import HumaDutFenceNextSlot HumaDutIrqFront HumaDutIrqExact
 HumaDutLoadHistory HumaDutReadTree HumaDutLoadFetch HumaDutFetchLine HumaDutModeTrace.
From Huma Require HumaStoreChecker.
From Huma Require Import HumaDutFenceNextFetch HumaDutModeNextLegal HumaDutModeNextFault
 HumaDutRobWrite HumaDutInterrupt.
Module FenceDenied.
Import RobFlags LoadDecode FenceFetch.
Lemma lower x : sf_key x = 0x12000073 -> LoadHistory.key x = 115.
Proof.
  intro J. unfold sf_key in J.
  apply (f_equal (fun z => z mod 2^15)) in J. cbn beta in J.
  rewrite <- Z.land_ones, Z.land_lor_distr_l, !Z.land_ones, Z.shiftl_mul_pow2 in J by lia.
  rewrite (proj2 (Z.mod_divide (bitSlice x 25 32 * 2^25) (2^15) ltac:(lia))) in J
    by (exists (bitSlice x 25 32 * 1024);lia).
  rewrite Z.lor_0_l in J. change (bitSlice x 0 15 mod 32768 = 115) in J.
  unfold LoadHistory.key,LoadHistory.opcode,LoadHistory.funct3.
  rewrite !bitSlice_alt in * by lia. unfold bitSlice' in *.
  change (x / 1 mod 32768 mod 32768 = 115) in J.
  change (Z.lor (Z.shiftl (x / 4096 mod 8) 12) (x / 1 mod 128) = 115).
  rewrite Z.div_1_r, Z.mod_mod in J by lia. rewrite Z.div_1_r.
  pose proof (Z.div_mod x 32768 ltac:(lia)) as E. rewrite J in E.
  set (q := x / 32768) in *. replace x with (115 + q*32768) by lia.
  replace (115 + q*32768) with (115 + (q*8)*4096) at 1 by lia.
  rewrite Z.div_add by lia. change (115 / 4096) with 0. rewrite Z.mod_add by lia.
  replace (115 + q*32768) with (115 + (q*256)*128) by lia.
  rewrite Z.mod_add by lia. reflexivity.
Qed.
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma denied :
  sf_key (word st 209152) = 0x12000073 ->
  permitted (word st 232776) (word st 232778) = false -> B 224016 true.
Proof.
  intros K D. rewrite <- (tvm d st H) in D.
  pose proof (tap_bit d st H 223448 94 947 ltac:(vm_compute;auto)) as P.
  pose proof (ModeNextLegal.ite d st H 74394 104 716 223448 (RV.lit 1 0) (RV.lit 1 1)
    _ false true ltac:(vm_compute;reflexivity) P eq_refl eq_refl) as G.
  rewrite (ReadRoute.bit_value _ _ _ _ G) in D.
  destruct (flag st 223448); [|discriminate].
  pose proof (tap_bit d st H 223587 251 344 ltac:(vm_compute;auto)) as R.
  pose proof (gate_or d st H 223601 266 179 223448 223587 _ _
    ltac:(vm_compute;reflexivity) P R) as U1.
  pose proof (FenceDecode.sf_equal d st H) as U2.
  unfold FenceDecode.sf_hit in U2. rewrite canonical,K in U2.
  pose proof (ReadRoute.logic_mux d st H 223614 267 721 209449 223601 223587 _ _ _
    ltac:(vm_compute;reflexivity) U2 U1 R) as X223614.
  change (B 223614 true) in X223614.
  pose proof (eq_trans (LoadHistory.canonical st) (lower _ K)) as V.
  assert (X209438 : B 209438 false).
  { pose proof (decode_eq _ _ H 209438 198 116 4211 ltac:(vm_compute;reflexivity) ltac:(lia)) as U.
    unfold hit in U. rewrite V in U. exact U. }
  pose proof (ModeNextLegal.skip d st H 223662 820 198 209438 223648 223614 820 47 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X209438 X223614) as X223662.
  assert (X209427 : B 209427 false).
  { pose proof (decode_eq _ _ H 209427 198 115 8307 ltac:(vm_compute;reflexivity) ltac:(lia)) as U.
    unfold hit in U. rewrite V in U. exact U. }
  pose proof (ModeNextLegal.skip d st H 223725 821 148 209427 223711 223662 821 63 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X209427 X223662) as X223725.
  assert (X209426 : B 209426 false).
  { pose proof (decode_eq _ _ H 209426 198 114 12403 ltac:(vm_compute;reflexivity) ltac:(lia)) as U.
    unfold hit in U. rewrite V in U. exact U. }
  pose proof (ModeNextLegal.skip d st H 223805 821 608 209426 223787 223725 821 498 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X209426 X223725) as X223805.
  assert (X209413 : B 209413 false).
  { pose proof (decode_eq _ _ H 209413 198 113 20595 ltac:(vm_compute;reflexivity) ltac:(lia)) as U.
    unfold hit in U. rewrite V in U. exact U. }
  pose proof (ModeNextLegal.skip d st H 223863 822 37 209413 223850 223805 821 939 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X209413 X223805) as X223863.
  assert (X209404 : B 209404 false).
  { pose proof (decode_eq _ _ H 209404 198 112 24691 ltac:(vm_compute;reflexivity) ltac:(lia)) as U.
    unfold hit in U. rewrite V in U. exact U. }
  pose proof (ModeNextLegal.skip d st H 223932 823 198 209404 223919 223863 823 22 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X209404 X223863) as X223932.
  assert (X209402 : B 209402 false).
  { pose proof (decode_eq _ _ H 209402 198 111 28787 ltac:(vm_compute;reflexivity) ltac:(lia)) as U.
    unfold hit in U. rewrite V in U. exact U. }
  pose proof (ModeNextLegal.skip d st H 224016 824 15 209402 224000 223932 823 902 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X209402 X223932) as X224016.
  exact X224016.
Qed.
Lemma illegal :
  PhysicalGuard.active st -> accepted st = true ->
  sf_key (word st 209152) = 0x12000073 ->
  permitted (word st 232776) (word st 232778) = false -> flag st 99521 = true.
Proof.
  intros A J K D0. pose proof (denied K D0) as Y.
  unfold accepted in J. apply andb_true_iff in J as [I E]. apply negb_true_iff in I.
  pose proof (FenceDecode.step d st H) as P. rewrite E in P.
  pose proof (FenceDecode.skip d st H) as U. rewrite I in U.
  assert (Q : B 104581 true) by exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) (proj1 A)).
  pose proof (tap_bit _ _ H 216371 436 942 ltac:(vm_compute;auto)) as D.
  pose proof (gate_and _ _ H 224027 824 160 209125 224016 _ _ ltac:(vm_compute;reflexivity) P Y) as D1.
  pose proof (gate_or _ _ H 224041 824 305 216371 224027 _ _ ltac:(vm_compute;reflexivity) D D1) as D2.
  pose proof (gate_and _ _ H 224056 824 450 104581 224041 _ _ ltac:(vm_compute;reflexivity) Q D2) as D3.
  pose proof (gate_drop _ _ H 224069 824 595 208728 224056 _ _ ltac:(vm_compute;reflexivity) U D3) as D4.
  pose proof (ReadRoute.bit_value _ _ _ _ D4) as L. unfold flag at 1 in L.
  destruct (PhysicalPc.get d st H 99521 1 831 429 ltac:(vm_compute;auto)) as [W _].
  change (0<=word st 99521<2) in W.
  unfold flag. apply Z.eqb_eq. destruct (Z.eq_dec (word st 99521) 0) as [N|N];[|lia].
  rewrite (ModeNextFault.no_illegal d st H N) in L.
  destruct (flag st 216371);discriminate L.
Qed.
End Run.

Lemma synchronous start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  let old := fst (snapshots j) in
  Priority.event (env j) (env (S j)) old i ->
  FenceSlot.barrier (kind old i) -> exceptions old i = false ->
  CsrIrq.synchronous old = false.
Proof.
  intros L I old V K P.
  pose proof (FenceSlot.at_head _ _ _ _ i L I V K) as Z0. subst i.
  destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
  unfold CsrIrq.synchronous. rewrite (control_logic d old H),(RobWrite.ebreak d old H),P.
  destruct K as [->|[->| ->]];rewrite andb_false_r;reflexivity.
Qed.

(* A conditional difference between reference and DUT. The assertion
   about reachability of such a ROB entry is deliberately separate. *)
Theorem mismatch start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) old i ->
  CsrIrq.taken old = false -> accepted st = true ->
  sf_key (FetchLine.instruction old i) = 0x12000073 ->
  permitted (TrapLogic.mode old) (word old 235490) = false ->
  kind old i = 12 -> exceptions old i = false ->
  flag st 99521 = true /\ CsrIrq.synchronous old = false /\
  ~ CsrIrq.arbitration old st.
Proof.
  intros L old st i V T A K D X P.
  pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
  pose proof (synchronous _ _ _ _ i L I V (or_intror (or_intror X)) P) as N.
  pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) V) as Act.
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (LoadFetch.fetch _ _ _ _ L Act) as F.
  pose proof (FetchLine.previous _ _ _ _ i L I) as Q.
  destruct (ModeTrace.captured _ _ _ _ L) as [M [_ U]]. fold st old i in F,Q,M,U.
  assert (R : flag st 99521 = true).
  { apply (illegal d st H Act A); [rewrite F,A,Q | rewrite M,U];assumption. }
  fold old in N. split;[exact R|]. split;[exact N|].
  intros [_ E]. specialize (E T). rewrite R,N in E. discriminate.
Qed.
End FenceDenied.
