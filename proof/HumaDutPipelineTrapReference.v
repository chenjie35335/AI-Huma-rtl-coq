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
From Huma Require Import HumaDutCsrNormalRef.
From Huma Require Import HumaDutCsrNormalCheck.
From Huma Require Import HumaDutCsrNormalPins.
Module PipelineTrapReference.
Import CsrNormalPins CsrNormalRef.
(* Follow both the last instruction candidate and the synchronous
   trap override. The unselected register may see a CSR side effect. *)
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation G := (good d st).
Local Notation B := (PhysicalGuard.read d st).
Lemma run even a q ids vals :
  PhysicalGuard.active st -> flag st 208728 = false -> flag st 99521 = true -> 0 <= a < 2^12 ->
  G 32 (node q) (word st q) ->
  (forall i, (i<6)%nat -> operand_valid even (atp vals i)) ->
  cone even a q ids vals ->
  G 32 (node (id (atp ids 32))) (word st (id (atp ids 33))) /\
  G 32 (node (id (atp ids 29)))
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
  pose proof (input_value d st H even _ (V 0%nat ltac:(lia))) as W0.
  pose proof (input_value d st H even _ (V 1%nat ltac:(lia))) as W1.
  pose proof (input_value d st H even _ (V 2%nat ltac:(lia))) as W2.
  pose proof (input_value d st H even _ (V 3%nat ltac:(lia))) as W3.
  pose proof (input_value d st H even _ (V 4%nat ltac:(lia))) as W4.
  pose proof (input_value d st H even _ (V 5%nat ltac:(lia))) as W5.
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
  split;[exact L32|].
  change (G 32 (node (id (atp ids 29))) (
    let x0 := if writes st then if word st 216475 =? a then trim even (data st (atp vals 0)) else word st q else word st q in
    let x1 := if modifies st 8307 then if word st 216475 =? a then trim even (data st (atp vals 1)) else x0 else x0 in
    let x2 := if modifies st 12403 then if word st 216475 =? a then trim even (data st (atp vals 2)) else x1 else x1 in
    let x3 := if writes_i st then if word st 216475 =? a then trim even (data st (atp vals 3)) else x2 else x2 in
    let x4 := if modifies st 24691 then if word st 216475 =? a then trim even (data st (atp vals 4)) else x3 else x3 in
    let x5 := if clears_i st then if word st 216475 =? a then trim even (data st (atp vals 5)) else x4 else x4 in
    if flag st 209125 then x5 else word st q)) in L29.
  clear - L29 NoI. revert L29. unfold enabled,asserted,candidate,LoadDecode.accepted.
  rewrite NoI. destruct (flag st 209125);try exact (fun X => X).
  destruct (word st 216475 =? a);cbn [andb negb].
  all: destruct (clears_i st), (modifies st 24691), (writes_i st), (modifies st 12403),
    (modifies st 8307), (writes st);exact (fun X => X).
Qed.
End Run.
Definition reference c ids := forall d st, observed d st -> PhysicalGuard.active st ->
  flag st 208728 = false -> flag st 99521 = true ->
  good d st 32 (node (spec (cs c))) (word st (id (atp ids 33))) /\
  good d st 32 (node (id (atp ids 29))) (value_of st c).
Lemma checked c ids :
  0 <= addr c < 2^12 ->
  (exists p n, located p n (pre (cs c)) 32) ->
  (forall i, (i<6)%nat -> CsrNormalRef.operand_valid (addr c =? 0x141) (atp (operands c) i)) ->
  CsrNormalRef.cone (addr c =? 0x141) (addr c) (pre (cs c)) ids (operands c) ->
  id (atp ids 32) = spec (cs c) -> reference c ids.
Proof.
  intros A Q V T N d st H Act I F. rewrite <- N.
  exact (run _ _ H _ _ _ _ _ Act I F A (read_word _ _ H _ _ Q) V T).
Qed.
Lemma ref39 : reference csr39 path39.
Proof.
  apply (checked _ path39).
  - cbv [addr csr39]. lia.
  - exists 846%nat, 804%nat. vm_compute;auto.
  - intros [|[|[|[|[|[|i]]]]]] B;try lia;vm_compute;intuition discriminate.
  - apply (CsrNormalCheck.correct (pages path39)). vm_compute. reflexivity.
  - reflexivity.
Qed.
Lemma ref40 : reference csr40 path40.
Proof.
  apply (checked _ path40).
  - cbv [addr csr40]. lia.
  - exists 846%nat, 802%nat. vm_compute;auto.
  - intros [|[|[|[|[|[|i]]]]]] B;try lia;vm_compute;intuition discriminate.
  - apply (CsrNormalCheck.correct (pages path40)). vm_compute. reflexivity.
  - reflexivity.
Qed.
Lemma ref41 : reference csr41 path41.
Proof.
  apply (checked _ path41).
  - cbv [addr csr41]. lia.
  - exists 846%nat, 813%nat. vm_compute;auto.
  - intros [|[|[|[|[|[|i]]]]]] B;try lia;vm_compute;intuition discriminate.
  - apply (CsrNormalCheck.correct (pages path41)). vm_compute. reflexivity.
  - reflexivity.
Qed.
Lemma ref45 : reference csr45 path45.
Proof.
  apply (checked _ path45).
  - cbv [addr csr45]. lia.
  - exists 846%nat, 835%nat. vm_compute;auto.
  - intros [|[|[|[|[|[|i]]]]]] B;try lia;vm_compute;intuition discriminate.
  - apply (CsrNormalCheck.correct (pages path45)). vm_compute. reflexivity.
  - reflexivity.
Qed.
Lemma ref47 : reference csr47 path47.
Proof.
  apply (checked _ path47).
  - cbv [addr csr47]. lia.
  - exists 846%nat, 836%nat. vm_compute;auto.
  - intros [|[|[|[|[|[|i]]]]]] B;try lia;vm_compute;intuition discriminate.
  - apply (CsrNormalCheck.correct (pages path47)). vm_compute. reflexivity.
  - reflexivity.
Qed.
Lemma ref48 : reference csr48 path48.
Proof.
  apply (checked _ path48).
  - cbv [addr csr48]. lia.
  - exists 846%nat, 838%nat. vm_compute;auto.
  - intros [|[|[|[|[|[|i]]]]]] B;try lia;vm_compute;intuition discriminate.
  - apply (CsrNormalCheck.correct (pages path48)). vm_compute. reflexivity.
  - reflexivity.
Qed.
End PipelineTrapReference.
