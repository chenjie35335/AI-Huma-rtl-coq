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
Module BankDut.
(* The monitor pre/post samples belong to the same edge. The update
   bus is shared except for MIDELEG's sparse per-bit write mask. *)
Definition capture c := forall d old st,
  observed d old -> DutEdge.updates d old st ->
  word st (post (cs c)) =
    if CsrReadonly.write old (addr c) then dut_value old c else word st (pre (cs c)).
Section FullMask.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Local Notation G := (good d st).
Lemma full g q a b c e f p3 p4 n1 n2 n3 n4 n5 x :
  row_at cells 309 n1 = Some (assignment a 32 (VExprBinOp VBinBAnd (node 323818) (mask32 g))) ->
  row_at cells 309 n2 = Some (assignment b 32 (VExprUniOp VUniNeg (RV.resize 32 (mask32 g)))) ->
  row_at cells p3 n3 = Some (assignment c 32 (VExprBinOp VBinBAnd (node q) (node b))) ->
  row_at cells p4 n4 = Some (assignment e 32 (VExprBinOp VBinBAnd (node a) (mask32 g))) ->
  row_at cells 322 n5 = Some (assignment f 32 (VExprBinOp VBinBOr (node c) (node e))) ->
  B g true -> G 32 (node q) x -> word st f = word st 323818.
Proof.
  intros T1 T2 T3 T4 T5 A Q.
  assert (W : G 32 (node 323818) (word st 323818)) by
    exact (good_tap _ _ H 32 (Tap 323818 32 None 198%nat 9%nat) ltac:(lia) ltac:(vm_compute;auto)).
  pose proof (CsrWrite.all_bits d st _ A) as M.
  pose proof (CsrWrite.pass_mask d st H _ _ _ _ _ _ T1 W M) as Y.
  assert (N : G 32 (node b) 0).
  { apply (CsrWrite.drive d st H _ _ _ _ 0 T2 ltac:(lia)).
    unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. fold (ev d st). now rewrite M. }
  pose proof (CsrWrite.clear_mask d st H _ _ _ _ _ _ T3 Q (proj2 N)) as J.
  pose proof (CsrWrite.pass_mask d st H _ _ _ _ _ _ T4 Y M) as K.
  apply (CsrWrite.same d st). apply (CsrWrite.drive d st H _ _ _ _ _ T5 (proj1 W)).
  destruct J as [_ J]. destruct K as [_ K]. unfold ev. cbn [evalExpr]. fold (ev d st).
  rewrite J,K.
  change (value 32 (Z.lor 0 ((word st 323818 mod 2^32) mod 2^32)) = value 32 (word st 323818)).
  now rewrite Z.lor_0_l,Z.mod_mod,(Z.mod_small _ _ (proj1 W)) by lia.
Qed.
End FullMask.
Lemma dut34 : capture csr34.
Proof.
  intros d old st H U.
  pose proof (CsrReadonly.select d old H 57278 941 0x340
    ltac:(vm_compute;reflexivity) ltac:(lia)) as A.
  pose proof (tap_bit d old H 57254 302 524 ltac:(vm_compute;auto)) as E.
  pose proof (gate_and d old H 57279 306 238 57254 57278 _ _
    ltac:(vm_compute;reflexivity) E A) as B.
  change (PhysicalGuard.read d old 57279 (CsrReadonly.write old 0x340)) in B.
  assert (Q : good d old 32 (node 235489) (word old 235489)) by exact (good_tap _ _ H 32 (Tap 235489 32 None 848%nat 848%nat) ltac:(lia) ltac:(vm_compute;auto)).
  assert (F : good d old 32 (node 57371) (word old 57371)) by exact (good_tap _ _ H 32 (Tap 57371 32 None 322%nat 714%nat) ltac:(lia) ltac:(vm_compute;auto)).
  pose proof (CsrReadonly.passthrough d old H 323650 928 235489 _ ltac:(vm_compute;reflexivity) Q) as Y.
  pose proof (mux d old H 323649 325 167 32 57279 (node 57371) (node 323650) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) B F Y) as M.
  pose proof (CsrReadonly.sample d old H st 232777 32 235489 846 811 848 848 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) Q) as X.
  pose proof (CsrReadonly.sample d old H st 232790 32 323649 846 824 325 167 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) M) as Z0.
  cbn [post pre cs addr dut_value result csr34 bank34]. rewrite X,Z0.
  destruct (CsrReadonly.write old 0x340);[|reflexivity].
  exact (full d old H 57279 235489 57367 57368 57369 57370 57371 315 315 31 32 322 321 714 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) B Q).
Qed.
Lemma dut35 : capture csr35.
Proof.
  intros d old st H U.
  pose proof (CsrReadonly.select d old H 57265 935 0x305
    ltac:(vm_compute;reflexivity) ltac:(lia)) as A.
  pose proof (tap_bit d old H 57254 302 524 ltac:(vm_compute;auto)) as E.
  pose proof (gate_and d old H 57266 306 232 57254 57265 _ _
    ltac:(vm_compute;reflexivity) E A) as B.
  change (PhysicalGuard.read d old 57266 (CsrReadonly.write old 0x305)) in B.
  assert (Q : good d old 32 (node 235475) (word old 235475)) by exact (good_tap _ _ H 32 (Tap 235475 32 None 848%nat 834%nat) ltac:(lia) ltac:(vm_compute;auto)).
  assert (F : good d old 32 (node 57314) (word old 57314)) by exact (good_tap _ _ H 32 (Tap 57314 32 None 322%nat 710%nat) ltac:(lia) ltac:(vm_compute;auto)).
  pose proof (CsrReadonly.passthrough d old H 323806 926 235475 _ ltac:(vm_compute;reflexivity) Q) as Y.
  pose proof (mux d old H 323805 325 166 32 57266 (node 57314) (node 323806) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) B F Y) as M.
  pose proof (CsrReadonly.sample d old H st 232780 32 235475 846 814 848 834 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) Q) as X.
  pose proof (CsrReadonly.sample d old H st 232793 32 323805 846 827 325 166 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) M) as Z0.
  cbn [post pre cs addr dut_value result csr35 bank35]. rewrite X,Z0.
  destruct (CsrReadonly.write old 0x305);[|reflexivity].
  exact (full d old H 57266 235475 57310 57311 57312 57313 57314 315 315 20 21 314 313 710 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) B Q).
Qed.
Lemma dut42 : capture csr42.
Proof.
  intros d old st H U.
  pose proof (CsrReadonly.select d old H 57284 944 0x302
    ltac:(vm_compute;reflexivity) ltac:(lia)) as A.
  pose proof (tap_bit d old H 57254 302 524 ltac:(vm_compute;auto)) as E.
  pose proof (gate_and d old H 57285 306 241 57254 57284 _ _
    ltac:(vm_compute;reflexivity) E A) as B.
  change (PhysicalGuard.read d old 57285 (CsrReadonly.write old 0x302)) in B.
  assert (Q : good d old 32 (node 235492) (word old 235492)) by exact (good_tap _ _ H 32 (Tap 235492 32 None 848%nat 851%nat) ltac:(lia) ltac:(vm_compute;auto)).
  assert (F : good d old 32 (node 57396) (word old 57396)) by exact (good_tap _ _ H 32 (Tap 57396 32 None 322%nat 716%nat) ltac:(lia) ltac:(vm_compute;auto)).
  pose proof (CsrReadonly.passthrough d old H 323616 925 235492 _ ltac:(vm_compute;reflexivity) Q) as Y.
  pose proof (mux d old H 323615 325 169 32 57285 (node 57396) (node 323616) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) B F Y) as M.
  pose proof (CsrReadonly.sample d old H st 232769 32 235492 846 803 848 851 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) Q) as X.
  pose proof (CsrReadonly.sample d old H st 232782 32 323615 846 816 325 169 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) M) as Z0.
  cbn [post pre cs addr dut_value result csr42 bank42]. rewrite X,Z0.
  destruct (CsrReadonly.write old 0x302);[|reflexivity].
  exact (full d old H 57285 235492 57392 57393 57394 57395 57396 316 315 38 39 0 325 716 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) B Q).
Qed.
Lemma dut43 : capture csr43.
Proof.
  intros d old st H U.
  pose proof (CsrReadonly.select d old H 57282 943 0x303
    ltac:(vm_compute;reflexivity) ltac:(lia)) as A.
  pose proof (tap_bit d old H 57254 302 524 ltac:(vm_compute;auto)) as E.
  pose proof (gate_and d old H 57283 306 240 57254 57282 _ _
    ltac:(vm_compute;reflexivity) E A) as B.
  change (PhysicalGuard.read d old 57283 (CsrReadonly.write old 0x303)) in B.
  assert (Q : good d old 32 (node 235491) (word old 235491)) by exact (good_tap _ _ H 32 (Tap 235491 32 None 848%nat 850%nat) ltac:(lia) ltac:(vm_compute;auto)).
  assert (F : good d old 32 (node 57389) (word old 57389)) by exact (good_tap _ _ H 32 (Tap 57389 32 None 322%nat 715%nat) ltac:(lia) ltac:(vm_compute;auto)).
  pose proof (CsrReadonly.passthrough d old H 323625 918 235491 _ ltac:(vm_compute;reflexivity) Q) as Y.
  pose proof (mux d old H 323623 325 168 32 57283 (node 57389) (node 323625) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) B F Y) as M.
  pose proof (CsrReadonly.sample d old H st 232772 32 235491 846 806 848 850 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) Q) as X.
  pose proof (CsrReadonly.sample d old H st 232785 32 323623 846 819 325 168 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) M) as Z0.
  cbn [post pre cs addr dut_value result csr43 bank43]. rewrite X,Z0.
  reflexivity.
Qed.
Lemma dut46 : capture csr46.
Proof.
  intros d old st H U.
  pose proof (CsrReadonly.select d old H 57288 946 0x105
    ltac:(vm_compute;reflexivity) ltac:(lia)) as A.
  pose proof (tap_bit d old H 57254 302 524 ltac:(vm_compute;auto)) as E.
  pose proof (gate_and d old H 57289 306 243 57254 57288 _ _
    ltac:(vm_compute;reflexivity) E A) as B.
  change (PhysicalGuard.read d old 57289 (CsrReadonly.write old 0x105)) in B.
  assert (Q : good d old 32 (node 235477) (word old 235477)) by exact (good_tap _ _ H 32 (Tap 235477 32 None 848%nat 836%nat) ltac:(lia) ltac:(vm_compute;auto)).
  assert (F : good d old 32 (node 57410) (word old 57410)) by exact (good_tap _ _ H 32 (Tap 57410 32 None 322%nat 718%nat) ltac:(lia) ltac:(vm_compute;auto)).
  pose proof (CsrReadonly.passthrough d old H 323572 927 235477 _ ltac:(vm_compute;reflexivity) Q) as Y.
  pose proof (mux d old H 323571 325 170 32 57289 (node 57410) (node 323572) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) B F Y) as M.
  pose proof (CsrReadonly.sample d old H st 232805 32 235477 846 839 848 836 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) Q) as X.
  pose proof (CsrReadonly.sample d old H st 232799 32 323571 846 833 325 170 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) M) as Z0.
  cbn [post pre cs addr dut_value result csr46 bank46]. rewrite X,Z0.
  destruct (CsrReadonly.write old 0x105);[|reflexivity].
  exact (full d old H 57289 235477 57406 57407 57408 57409 57410 316 316 43 44 4 3 718 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) B Q).
Qed.
Lemma dut52 : capture csr52.
Proof.
  intros d old st H U.
  pose proof (CsrReadonly.select d old H 57293 948 0x140
    ltac:(vm_compute;reflexivity) ltac:(lia)) as A.
  pose proof (tap_bit d old H 57254 302 524 ltac:(vm_compute;auto)) as E.
  pose proof (gate_and d old H 57294 306 245 57254 57293 _ _
    ltac:(vm_compute;reflexivity) E A) as B.
  change (PhysicalGuard.read d old 57294 (CsrReadonly.write old 0x140)) in B.
  assert (Q : good d old 32 (node 235479) (word old 235479)) by exact (good_tap _ _ H 32 (Tap 235479 32 None 848%nat 838%nat) ltac:(lia) ltac:(vm_compute;auto)).
  assert (F : good d old 32 (node 57424) (word old 57424)) by exact (good_tap _ _ H 32 (Tap 57424 32 None 322%nat 720%nat) ltac:(lia) ltac:(vm_compute;auto)).
  pose proof (CsrReadonly.passthrough d old H 323473 929 235479 _ ltac:(vm_compute;reflexivity) Q) as Y.
  pose proof (mux d old H 323472 325 171 32 57294 (node 57424) (node 323473) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) B F Y) as M.
  pose proof (CsrReadonly.sample d old H st 232803 32 235479 846 837 848 838 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) Q) as X.
  pose proof (CsrReadonly.sample d old H st 232797 32 323472 846 831 325 171 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) M) as Z0.
  cbn [post pre cs addr dut_value result csr52 bank52]. rewrite X,Z0.
  destruct (CsrReadonly.write old 0x140);[|reflexivity].
  exact (full d old H 57294 235479 57420 57421 57422 57423 57424 316 316 48 49 8 7 720 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) B Q).
Qed.
Lemma dut53 : capture csr53.
Proof.
  intros d old st H U.
  pose proof (CsrReadonly.select d old H 57297 950 0x180
    ltac:(vm_compute;reflexivity) ltac:(lia)) as A.
  pose proof (tap_bit d old H 57254 302 524 ltac:(vm_compute;auto)) as E.
  pose proof (gate_and d old H 57298 306 247 57254 57297 _ _
    ltac:(vm_compute;reflexivity) E A) as B.
  change (PhysicalGuard.read d old 57298 (CsrReadonly.write old 0x180)) in B.
  assert (W : PhysicalGuard.read d old 57435 (CsrReadonly.write old 0x180)).
  { apply (compute _ _ H 57435 1 309 53
      (VExprBinOp VBinBAnd (node 57298) (RV.lit 1 1)) _ ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in B.
    rewrite B. destruct (CsrReadonly.write old 0x180);reflexivity. }
  assert (Q : good d old 32 (node 235481) (word old 235481)) by exact (good_tap _ _ H 32 (Tap 235481 32 None 848%nat 840%nat) ltac:(lia) ltac:(vm_compute;auto)).
  assert (F : good d old 32 (node 57441) (word old 57441)) by exact (good_tap _ _ H 32 (Tap 57441 32 None 322%nat 722%nat) ltac:(lia) ltac:(vm_compute;auto)).
  pose proof (CsrReadonly.passthrough d old H 323427 932 235481 _ ltac:(vm_compute;reflexivity) Q) as Y.
  pose proof (mux d old H 323426 325 172 32 57435 (node 57441) (node 323427) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) W F Y) as M.
  pose proof (CsrReadonly.sample d old H st 232800 32 235481 846 834 848 840 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) Q) as X.
  pose proof (CsrReadonly.sample d old H st 232794 32 323426 846 828 325 172 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) M) as Z0.
  cbn [post pre cs addr dut_value result csr53 bank53]. rewrite X,Z0.
  destruct (CsrReadonly.write old 0x180);[|reflexivity].
  exact (full d old H 57298 235481 57436 57437 57439 57440 57441 316 316 54 55 13 12 722 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) B Q).
Qed.
Lemma captured j c : BankPins.lookup j = Some c -> capture c.
Proof.
  repeat first [discriminate|destruct j].
  all: intro E; inversion E;subst c.
  - exact dut34.
  - exact dut35.
  - exact dut42.
  - exact dut43.
  - exact dut46.
  - exact dut52.
  - exact dut53.
Qed.
End BankDut.
