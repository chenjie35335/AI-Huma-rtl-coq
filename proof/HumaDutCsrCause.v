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
From Huma Require Import HumaDutReadRoute.
From Huma Require HumaEmbed.
From Huma Require Import HumaDutBankRead HumaDutTrapAgreement HumaDutTrapCases.
From Huma Require Import HumaDutPc HumaDutModeDut HumaDutIrqTarget HumaDutIrqVector.
Module CsrCause.
Definition pack irq c := parts (Z.b2z irq) (parts 0 c 27 4) 1 31.
Definition encode c := parts 134217728 c 28 4.
Definition payload b c := join 32 31 (node b) (join 31 4 (RV.lit 27 0) (node c)).
Lemma packed b c : 0<=c<2^4 -> 0<=pack b c<2^32 /\ pack true c = encode c.
Proof.
  intro R. change (0<=c<16) in R.
  assert (D:c=0 \/ c=1 \/ c=2 \/ c=3 \/ c=4 \/ c=5 \/ c=6 \/ c=7 \/ c=8 \/ c=9 \/ c=10 \/ c=11 \/ c=12 \/ c=13 \/ c=14 \/ c=15) by lia.
  repeat destruct D as [D|D];subst c;destruct b;vm_compute;repeat constructor;discriminate.
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma payload_good b c p n q r : located p n b 1 -> located q r c 4 ->
  good d st 32 (payload b c) (pack (flag st b) (word st c)).
Proof.
  intros A B. destruct (PhysicalPc.get _ _ H _ _ _ _ B) as [R X].
  pose proof (join_value d st 27 4 (RV.lit 27 0) (node c) 0 _ ltac:(lia) ltac:(lia) eq_refl X) as Y.
  split;[exact (proj1 (packed _ _ R))|].
  exact (join_value d st 1 31 (node b) _ _ _ ltac:(lia) ltac:(lia) (tap_bit _ _ H _ _ _ A) Y).
Qed.
Lemma controls : CsrIrq.taken st = true ->
  flag st 57254 = false /\ PhysicalGuard.read d st 57099 (negb (flag st 57020)).
Proof.
  intro T. split.
  - rewrite (BankRead.grant_value d st H). unfold BankRead.grant.
    rewrite (IrqTarget.event_zero d st H T). destruct (flag st 89879);reflexivity.
  - pose proof (proj1 (ModeDut.controls d st H)) as V.
    assert (N : TrapAgreement.mismatch st = false).
    { unfold TrapAgreement.mismatch,TrapCases.conflict. rewrite T. reflexivity. }
    pose proof (TrapAgreement.agreement d st H) as A. rewrite N in A.
    change (Bool.eqb (flag st 57100) (flag st 89897) = true) in A.
    apply (proj1 (Bool.eqb_true_iff _ _)) in A.
    pose proof (ReadRoute.bit_value _ _ _ _ (gate_or _ _ H 57100 346 62 57020 57029 _ _
      ltac:(vm_compute;reflexivity) (tap_bit _ _ H 57020 343 16 ltac:(vm_compute;auto))
        (tap_bit _ _ H 57029 339 166 ltac:(vm_compute;auto)))) as C.
    rewrite C,(ReadRoute.bit_value _ _ _ _ (proj2 (CsrIrq.actual d st H))),T in A.
    destruct (flag st 57020),(flag st 57029);try exact V;discriminate A.
Qed.
Lemma dut40 next : DutEdge.updates d st next -> CsrIrq.taken st = true ->
  word next 232781 = (if flag st 57020 then encode (IrqVector.code st) else word next 232768).
Proof.
  intros U T. destruct (controls T) as [D S].
  pose proof (IrqTarget.pending d st H T) as P.
  pose proof (PhysicalPc.get _ _ H 235485 32 848 844 ltac:(vm_compute;auto)) as Q.
  pose proof (payload_good 57007 57075 104 633 357 310 ltac:(vm_compute;auto) ltac:(vm_compute;auto)) as B.
  pose proof (LoadLogic.mux d st H 323785 358 140 32 57020 (payload 57007 57075) (node 235485) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit _ _ H 57020 343 16 ltac:(vm_compute;auto)) B Q) as Y.
  pose proof (CsrReadonly.select d st H 57269 937 834 ltac:(vm_compute;reflexivity) ltac:(lia)) as A.
  pose proof (gate_and d st H 57271 306 234 57254 57269 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 57254 302 524 ltac:(vm_compute;auto)) A) as G.
  rewrite D in G.
  pose proof (LoadLogic.mux d st H 323784 359 98 32 57271 (node 57329) (node 323785) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) G (PhysicalPc.get _ _ H 57329 32 322 712 ltac:(vm_compute;auto)) Y) as M.
  rewrite (CsrReadonly.sample d st H next 232768 32 235485 846 802 848 844 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) Q),
    (CsrReadonly.sample d st H next 232781 32 323784 846 815 359 98 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) M).
  unfold IrqVector.code. destruct (flag st 57020);[|reflexivity].
  rewrite P. exact (proj2 (packed true _ (proj1 (PhysicalPc.get _ _ H 57075 4 357 310 ltac:(vm_compute;auto))))).
Qed.
Lemma dut45 next : DutEdge.updates d st next -> CsrIrq.taken st = true ->
  word next 232795 = (if negb (flag st 57020) then encode (IrqVector.code st) else word next 232801).
Proof.
  intros U T. destruct (controls T) as [D S].
  pose proof (IrqTarget.pending d st H T) as P.
  pose proof (PhysicalPc.get _ _ H 235478 32 848 837 ltac:(vm_compute;auto)) as Q.
  pose proof (payload_good 57008 57096 108 88 356 167 ltac:(vm_compute;auto) ltac:(vm_compute;auto)) as B.
  pose proof (LoadLogic.mux d st H 323565 357 309 32 57099 (payload 57008 57096) (node 235478) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S B Q) as Y.
  pose proof (CsrReadonly.select d st H 57290 947 322 ltac:(vm_compute;reflexivity) ltac:(lia)) as A.
  pose proof (gate_and d st H 57292 306 244 57254 57290 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 57254 302 524 ltac:(vm_compute;auto)) A) as G.
  rewrite D in G.
  pose proof (LoadLogic.mux d st H 323564 358 138 32 57292 (node 57417) (node 323565) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) G (PhysicalPc.get _ _ H 57417 32 322 719 ltac:(vm_compute;auto)) Y) as M.
  rewrite (CsrReadonly.sample d st H next 232801 32 235478 846 835 848 837 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) Q),
    (CsrReadonly.sample d st H next 232795 32 323564 846 829 358 138 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) M).
  unfold IrqVector.code. destruct (flag st 57020);[reflexivity|].
  rewrite P. exact (proj2 (packed true _ (proj1 (PhysicalPc.get _ _ H 57096 4 356 167 ltac:(vm_compute;auto))))).
Qed.
End Circuit.
End CsrCause.
