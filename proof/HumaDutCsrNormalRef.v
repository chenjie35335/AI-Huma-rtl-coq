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
From Huma Require Import HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrEvent
  HumaDutCsrSlots0 HumaDutCsrExact HumaDutCsrAlias HumaDutCsrReadonly
  HumaDutCsrWrite HumaDutCsrIrq HumaDutCsrStep HumaDutEdge.
Import CsrRoute PhysicalEvent.
From Huma Require Import HumaDutCsr HumaDutCsrCommands HumaDutLoadCore HumaDutLoadDecode
  HumaDutCsrSlots1 HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4.
Import LoadLogic CsrCommands.
From Huma Require Import HumaDutBankRef HumaDutBankPins HumaDutEdgeRetire.
Import BankRef BankPins CsrWrite.
From Huma Require Import HumaDutBankDut HumaDutCsrPrecise HumaCsrBank HumaCsr.
Import PhysicalCsr.
Local Open Scope Z_scope.
From Huma Require Import HumaDutBankStep HumaDutCsrRead HumaDutCsrPins HumaDutLoadHistory
  HumaDutLoadFetch HumaDutRobFlags HumaDutReadRoute.
From Huma Require HumaEmbed.
From Huma Require Import HumaDutBankRead HumaDutTrapLogic HumaDutTrapAgreement HumaDutTrapPriority
  HumaDutTrapCases HumaDutLdEnable HumaDutInterrupt HumaDutRetire.
From Huma Require Import HumaDutGrant HumaDutTransactions HumaDutPc HumaDutModeDut HumaDutCsrCause.
Import Transactions.
Module CsrNormalRef.
(* In the SEPC cone the netlist appends a zero bit directly to the
   upper 31 bits of every candidate. MEPC arrives on named nets. *)
Definition high t := Tap (id t) 32 (Some 1) (pg t) (ix t).
Definition source (even:bool) t :=
  if even then join 32 1 (tap_expr 31 (high t)) (RV.lit 1 0) else src t.
Definition trim (even:bool) x := if even then x/2*2 else x.
Definition operand_valid (even:bool) t :=
  if even then id t <> 0 /\ located (pg t) (ix t) (id t) 32 else operand_ok t.
Definition cone even (a q : Z) (ids vals : list pin) :=
  let v i := id (atp ids i) in
  let x i := source even (atp vals i) in
  row_at cells (pg (atp ids 0)) (ix (atp ids 0)) = Some (Bank.post (v 0%nat) 1 (test (node 216475) (RV.lit 12 a))) /\
  row_at cells (pg (atp ids 1)) (ix (atp ids 1)) = Some (Bank.mux (v 1%nat) (v 0%nat) (x 0%nat) (node q)) /\
  row_at cells (pg (atp ids 2)) (ix (atp ids 2)) = Some (Bank.mux (v 2%nat) 223308 (node (v 1%nat)) (node q)) /\
  row_at cells (pg (atp ids 3)) (ix (atp ids 3)) = Some (Bank.mux (v 3%nat) 96088 (node (v 2%nat)) (node q)) /\
  row_at cells (pg (atp ids 4)) (ix (atp ids 4)) = Some (Bank.mux (v 4%nat) 209438 (node (v 3%nat)) (node q)) /\
  row_at cells (pg (atp ids 5)) (ix (atp ids 5)) = Some (Bank.mux (v 5%nat) (v 0%nat) (x 1%nat) (node (v 4%nat))) /\
  row_at cells (pg (atp ids 6)) (ix (atp ids 6)) = Some (Bank.mux (v 6%nat) 223308 (node (v 5%nat)) (node (v 4%nat))) /\
  row_at cells (pg (atp ids 7)) (ix (atp ids 7)) = Some (Bank.mux (v 7%nat) 90726 (node (v 6%nat)) (node (v 4%nat))) /\
  row_at cells (pg (atp ids 8)) (ix (atp ids 8)) = Some (Bank.mux (v 8%nat) 98697 (node (v 7%nat)) (node (v 4%nat))) /\
  row_at cells (pg (atp ids 9)) (ix (atp ids 9)) = Some (Bank.mux (v 9%nat) 209427 (node (v 8%nat)) (node (v 4%nat))) /\
  row_at cells (pg (atp ids 10)) (ix (atp ids 10)) = Some (Bank.mux (v 10%nat) (v 0%nat) (x 2%nat) (node (v 9%nat))) /\
  row_at cells (pg (atp ids 11)) (ix (atp ids 11)) = Some (Bank.mux (v 11%nat) 223308 (node (v 10%nat)) (node (v 9%nat))) /\
  row_at cells (pg (atp ids 12)) (ix (atp ids 12)) = Some (Bank.mux (v 12%nat) 90726 (node (v 11%nat)) (node (v 9%nat))) /\
  row_at cells (pg (atp ids 13)) (ix (atp ids 13)) = Some (Bank.mux (v 13%nat) 98697 (node (v 12%nat)) (node (v 9%nat))) /\
  row_at cells (pg (atp ids 14)) (ix (atp ids 14)) = Some (Bank.mux (v 14%nat) 209426 (node (v 13%nat)) (node (v 9%nat))) /\
  row_at cells (pg (atp ids 15)) (ix (atp ids 15)) = Some (Bank.mux (v 15%nat) (v 0%nat) (x 3%nat) (node (v 14%nat))) /\
  row_at cells (pg (atp ids 16)) (ix (atp ids 16)) = Some (Bank.mux (v 16%nat) 223308 (node (v 15%nat)) (node (v 14%nat))) /\
  row_at cells (pg (atp ids 17)) (ix (atp ids 17)) = Some (Bank.mux (v 17%nat) 223394 (node (v 14%nat)) (node (v 16%nat))) /\
  row_at cells (pg (atp ids 18)) (ix (atp ids 18)) = Some (Bank.mux (v 18%nat) 209413 (node (v 17%nat)) (node (v 14%nat))) /\
  row_at cells (pg (atp ids 19)) (ix (atp ids 19)) = Some (Bank.mux (v 19%nat) (v 0%nat) (x 4%nat) (node (v 18%nat))) /\
  row_at cells (pg (atp ids 20)) (ix (atp ids 20)) = Some (Bank.mux (v 20%nat) 223308 (node (v 19%nat)) (node (v 18%nat))) /\
  row_at cells (pg (atp ids 21)) (ix (atp ids 21)) = Some (Bank.mux (v 21%nat) 90726 (node (v 20%nat)) (node (v 18%nat))) /\
  row_at cells (pg (atp ids 22)) (ix (atp ids 22)) = Some (Bank.mux (v 22%nat) 98697 (node (v 21%nat)) (node (v 18%nat))) /\
  row_at cells (pg (atp ids 23)) (ix (atp ids 23)) = Some (Bank.mux (v 23%nat) 209404 (node (v 22%nat)) (node (v 18%nat))) /\
  row_at cells (pg (atp ids 24)) (ix (atp ids 24)) = Some (Bank.mux (v 24%nat) (v 0%nat) (x 5%nat) (node (v 23%nat))) /\
  row_at cells (pg (atp ids 25)) (ix (atp ids 25)) = Some (Bank.mux (v 25%nat) 223308 (node (v 24%nat)) (node (v 23%nat))) /\
  row_at cells (pg (atp ids 26)) (ix (atp ids 26)) = Some (Bank.mux (v 26%nat) 90726 (node (v 25%nat)) (node (v 23%nat))) /\
  row_at cells (pg (atp ids 27)) (ix (atp ids 27)) = Some (Bank.mux (v 27%nat) 223326 (node (v 23%nat)) (node (v 26%nat))) /\
  row_at cells (pg (atp ids 28)) (ix (atp ids 28)) = Some (Bank.mux (v 28%nat) 209402 (node (v 27%nat)) (node (v 23%nat))) /\
  row_at cells (pg (atp ids 29)) (ix (atp ids 29)) = Some (Bank.mux (v 29%nat) 209125 (node (v 28%nat)) (node q)) /\
  row_at cells (pg (atp ids 30)) (ix (atp ids 30)) =
    Some (Bank.mux (v 30%nat) 99521 (node (v 33%nat)) (node (v 29%nat))) /\
  row_at cells (pg (atp ids 31)) (ix (atp ids 31)) =
    Some (Bank.mux (v 31%nat) 104581 (node (v 30%nat)) (node q)) /\
  row_at cells (pg (atp ids 32)) (ix (atp ids 32)) =
    Some (Bank.mux (v 32%nat) 208728 (node (v 34%nat)) (node (v 31%nat))) /\
  located (pg (atp ids 33)) (ix (atp ids 33)) (v 33%nat) 32 /\
  located (pg (atp ids 34)) (ix (atp ids 34)) (v 34%nat) 32.
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation G := (good d st).
Local Notation B := (PhysicalGuard.read d st).
Lemma input_value even t : operand_valid even t ->
  G 32 (source even t) (trim even (data st t)).
Proof.
  destruct even;[|apply (operand d st H)].
  destruct t as [k p n]. cbn [operand_valid pg ix id]. intros [N T].
  unfold data. cbn [id]. rewrite (proj2 (Z.eqb_neq _ _) N).
  pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ T)) as X.
  destruct (good_tap _ _ H 31 (Tap k 32 (Some 1) p n) ltac:(lia)
    ltac:(split;[exact T|vm_compute;repeat constructor;discriminate])) as [B R].
  pose proof (join_value d st 31 1 _ (RV.lit 1 0) _ 0 ltac:(lia) ltac:(lia) R eq_refl) as J.
  unfold parts in J. rewrite (Z.mod_small _ _ B),Z.shiftl_mul_pow2,Z.lor_0_r in J by lia.
  cbn [pick offset key] in J. rewrite bitSlice_alt in J by lia. unfold bitSlice' in J.
  change (ev d st (source true (P k p n)) = value 32 ((word st k/2 mod 2^31)*2)) in J.
  change (0<=word st k<4294967296) in X.
  pose proof (Z.div_mod (word st k) 2 ltac:(lia)) as W. pose proof (Z.mod_pos_bound (word st k) 2 ltac:(lia)) as Y.
  assert (D:0<=word st k/2<2^31) by (change (0<=word st k/2<2147483648);lia).
  rewrite (Z.mod_small _ _ D) in J. split;[change (0<=word st k/2*2<4294967296);lia|exact J].
Qed.
Lemma run even a q ids vals :
  PhysicalGuard.active st -> flag st 208728 = false -> flag st 99521 = false -> 0 <= a < 2^12 ->
  G 32 (node q) (word st q) ->
  (forall i, (i<6)%nat -> operand_valid even (atp vals i)) ->
  cone even a q ids vals ->
  G 32 (node (id (atp ids 32)))
    (if enabled st a then trim even (candidate st vals) else word st q).
Proof.
  unfold cone. cbn zeta.
  intros [Act _] NoI NoT A Z0 V (R0 & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19 & R20 & R21 & R22 & R23 & R24 & R25 & R26 & R27 & R28 & R29 & R30 & R31 & R32 & R33 & R34).
  pose proof (choose d st H _ _ _ _ R0 A) as Sel.
  assert (X104581 : B 104581 true) by
    exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) Act).
  pose proof (tap_bit _ _ H 90726 431 456 ltac:(vm_compute;auto)) as X90726.
  pose proof (tap_bit _ _ H 96088 819 719 ltac:(vm_compute;auto)) as X96088.
  pose proof (tap_bit _ _ H 98697 819 718 ltac:(vm_compute;auto)) as X98697.
  pose proof (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)) as X208728.
  pose proof (tap_bit _ _ H 209125 191 81 ltac:(vm_compute;auto)) as X209125.
  pose proof (tap_bit _ _ H 223308 819 265 ltac:(vm_compute;auto)) as X223308.
  pose proof (tap_bit _ _ H 223326 819 567 ltac:(vm_compute;auto)) as X223326.
  pose proof (tap_bit _ _ H 223394 819 568 ltac:(vm_compute;auto)) as X223394.
  pose proof (decode_eq _ _ H 209402 198 111 28787 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209402.
  pose proof (decode_eq _ _ H 209404 198 112 24691 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209404.
  pose proof (decode_eq _ _ H 209413 198 113 20595 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209413.
  pose proof (decode_eq _ _ H 209426 198 114 12403 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209426.
  pose proof (decode_eq _ _ H 209427 198 115 8307 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209427.
  pose proof (decode_eq _ _ H 209438 198 116 4211 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209438.
  pose proof (input_value even _ (V 0%nat ltac:(lia))) as W0.
  pose proof (input_value even _ (V 1%nat ltac:(lia))) as W1.
  pose proof (input_value even _ (V 2%nat ltac:(lia))) as W2.
  pose proof (input_value even _ (V 3%nat ltac:(lia))) as W3.
  pose proof (input_value even _ (V 4%nat ltac:(lia))) as W4.
  pose proof (input_value even _ (V 5%nat ltac:(lia))) as W5.
  pose proof (mux32 d st H _ _ _ _ _ _ _ _ _ R1 Sel W0 Z0) as L1.
  pose proof (mux32 d st H _ _ _ _ _ _ _ _ _ R2 X223308 L1 Z0) as L2.
  pose proof (mux32 d st H _ _ _ _ _ _ _ _ _ R3 X96088 L2 Z0) as L3.
  pose proof (mux32 d st H _ _ _ _ _ _ _ _ _ R4 X209438 L3 Z0) as L4.
  rewrite combine2 in L4.
  pose proof (mux32 d st H _ _ _ _ _ _ _ _ _ R5 Sel W1 L4) as L5.
  pose proof (mux32 d st H _ _ _ _ _ _ _ _ _ R6 X223308 L5 L4) as L6.
  pose proof (mux32 d st H _ _ _ _ _ _ _ _ _ R7 X90726 L6 L4) as L7.
  pose proof (mux32 d st H _ _ _ _ _ _ _ _ _ R8 X98697 L7 L4) as L8.
  pose proof (mux32 d st H _ _ _ _ _ _ _ _ _ R9 X209427 L8 L4) as L9.
  rewrite combine3 in L9.
  pose proof (mux32 d st H _ _ _ _ _ _ _ _ _ R10 Sel W2 L9) as L10.
  pose proof (mux32 d st H _ _ _ _ _ _ _ _ _ R11 X223308 L10 L9) as L11.
  pose proof (mux32 d st H _ _ _ _ _ _ _ _ _ R12 X90726 L11 L9) as L12.
  pose proof (mux32 d st H _ _ _ _ _ _ _ _ _ R13 X98697 L12 L9) as L13.
  pose proof (mux32 d st H _ _ _ _ _ _ _ _ _ R14 X209426 L13 L9) as L14.
  rewrite combine3 in L14.
  pose proof (mux32 d st H _ _ _ _ _ _ _ _ _ R15 Sel W3 L14) as L15.
  pose proof (mux32 d st H _ _ _ _ _ _ _ _ _ R16 X223308 L15 L14) as L16.
  pose proof (mux32 d st H _ _ _ _ _ _ _ _ _ R17 X223394 L14 L16) as L17.
  pose proof (mux32 d st H _ _ _ _ _ _ _ _ _ R18 X209413 L17 L14) as L18.
  rewrite alternate2 in L18.
  pose proof (mux32 d st H _ _ _ _ _ _ _ _ _ R19 Sel W4 L18) as L19.
  pose proof (mux32 d st H _ _ _ _ _ _ _ _ _ R20 X223308 L19 L18) as L20.
  pose proof (mux32 d st H _ _ _ _ _ _ _ _ _ R21 X90726 L20 L18) as L21.
  pose proof (mux32 d st H _ _ _ _ _ _ _ _ _ R22 X98697 L21 L18) as L22.
  pose proof (mux32 d st H _ _ _ _ _ _ _ _ _ R23 X209404 L22 L18) as L23.
  rewrite combine3 in L23.
  pose proof (mux32 d st H _ _ _ _ _ _ _ _ _ R24 Sel W5 L23) as L24.
  pose proof (mux32 d st H _ _ _ _ _ _ _ _ _ R25 X223308 L24 L23) as L25.
  pose proof (mux32 d st H _ _ _ _ _ _ _ _ _ R26 X90726 L25 L23) as L26.
  pose proof (mux32 d st H _ _ _ _ _ _ _ _ _ R27 X223326 L23 L26) as L27.
  pose proof (mux32 d st H _ _ _ _ _ _ _ _ _ R28 X209402 L27 L23) as L28.
  rewrite alternate3 in L28.
  pose proof (mux32 d st H _ _ _ _ _ _ _ _ _ R29 X209125 L28 Z0) as L29.
  pose proof (tap_bit d st H 99521 831 429 ltac:(vm_compute;auto)) as T.
  rewrite NoT in T. rewrite NoI in X208728.
  pose proof (mux32 d st H _ _ _ _ _ _ _ _ _ R30 T (PhysicalPc.get _ _ H _ _ _ _ R33) L29) as L30.
  pose proof (mux32 d st H _ _ _ _ _ _ _ _ _ R31 X104581 L30 Z0) as L31.
  pose proof (mux32 d st H _ _ _ _ _ _ _ _ _ R32 X208728 (PhysicalPc.get _ _ H _ _ _ _ R34) L31) as L32.
  change (G 32 (node (id (atp ids 32))) (
    let x0 := if writes st then if word st 216475 =? a then trim even (data st (atp vals 0)) else word st q else word st q in
    let x1 := if modifies st 8307 then if word st 216475 =? a then trim even (data st (atp vals 1)) else x0 else x0 in
    let x2 := if modifies st 12403 then if word st 216475 =? a then trim even (data st (atp vals 2)) else x1 else x1 in
    let x3 := if writes_i st then if word st 216475 =? a then trim even (data st (atp vals 3)) else x2 else x2 in
    let x4 := if modifies st 24691 then if word st 216475 =? a then trim even (data st (atp vals 4)) else x3 else x3 in
    let x5 := if clears_i st then if word st 216475 =? a then trim even (data st (atp vals 5)) else x4 else x4 in
    if flag st 209125 then x5 else word st q)) in L32.
  clear - L32 NoI. revert L32. unfold enabled,asserted,candidate,LoadDecode.accepted.
  rewrite NoI. destruct (flag st 209125);try exact (fun X => X).
  destruct (word st 216475 =? a);cbn [andb negb].
  all: destruct (clears_i st), (modifies st 24691), (writes_i st), (modifies st 12403),
    (modifies st 8307), (writes st);exact (fun X => X).
Qed.
End Run.
End CsrNormalRef.
