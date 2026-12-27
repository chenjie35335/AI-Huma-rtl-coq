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
From Huma Require Import HumaDutCsrNormalPins.
Import CsrNormalPins.
Module CsrNormalDut.
(* The diagnostic ROB / CSR mismatch can occur only on a real
   exception. Normal retirement disables both hardware trap writers. *)
Lemma fault_only k p ill irq flush reserved :
  TrapCases.rob k p ill irq flush = false ->
  TrapCases.conflict k p ill irq flush reserved = false.
Proof.
  unfold TrapCases.rob,TrapCases.conflict.
  destruct irq,flush;try reflexivity;try discriminate.
  destruct (TrapCases.pf p || ill),(k =? 9);try discriminate;now rewrite andb_false_r.
Qed.
Lemma controls d st : observed d st -> LdEnable.trap st = false ->
  PhysicalGuard.read d st 57020 false /\ PhysicalGuard.read d st 57099 false.
Proof.
  intros H T. pose proof (ReadRoute.bit_value _ _ _ _ (proj2 (CsrIrq.actual d st H))) as C.
  change (flag st 89897 = LdEnable.trap st) in C. rewrite T in C.
  pose proof (TrapAgreement.agreement d st H) as A.
  assert (N : TrapAgreement.mismatch st = false).
  { unfold TrapAgreement.mismatch. apply fault_only.
    rewrite <- (ReadRoute.bit_value _ _ _ _ (TrapAgreement.exception d st H)). exact C. }
  rewrite N,C in A.
  pose proof (tap_bit d st H 57020 343 16 ltac:(vm_compute;auto)) as M.
  pose proof (tap_bit d st H 57029 339 166 ltac:(vm_compute;auto)) as S.
  pose proof (proj1 (ModeDut.controls d st H)) as V.
  rewrite (ReadRoute.bit_value _ _ _ _ (gate_or _ _ H 57100 346 62 57020 57029 _ _
      ltac:(vm_compute;reflexivity) M S)) in A.
  destruct (flag st 57020),(flag st 57029);try discriminate A;exact (conj M V).
Qed.
Definition capture c := forall d old st,
  observed d old -> DutEdge.updates d old st -> LdEnable.trap old = false ->
  word st (post (cs c)) =
    if CsrReadonly.write old (addr c) then word old 323818 else word st (pre (cs c)).
Lemma dut39 : capture csr39.
Proof.
  intros d old st H U T.
  destruct (controls d old H T) as [D S].
  pose proof (CsrReadonly.select d old H 57267 936 0x341
    ltac:(vm_compute;reflexivity) ltac:(lia)) as A.
  pose proof (tap_bit d old H 57254 302 524 ltac:(vm_compute;auto)) as E.
  pose proof (gate_and d old H 57268 306 233 57254 57267 _ _
    ltac:(vm_compute;reflexivity) E A) as B.
  change (PhysicalGuard.read d old 57268 (CsrReadonly.write old 0x341)) in B.
  pose proof (PhysicalPc.get d old H 235484 32 848 843 ltac:(vm_compute;auto)) as Q.
  pose proof (PhysicalPc.get d old H 57322 32 322 711 ltac:(vm_compute;auto)) as F.
  pose proof (LoadLogic.mux d old H 323793 346 68 32 57020 (node 130106) (node 235484) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) D (PhysicalPc.get d old H 130106 32 267 631 ltac:(vm_compute;auto)) Q) as Y.
  pose proof (LoadLogic.mux d old H 323792 348 243 32 57268 (node 57322) (node 323793) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) B F Y) as M.
  pose proof (CsrReadonly.sample d old H st 232770 32 235484 846 804 848 843 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) Q) as X.
  pose proof (CsrReadonly.sample d old H st 232783 32 323792 846 817 348 243 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) M) as Z0.
  cbn [post pre cs addr csr39 bank39]. rewrite X,Z0.
  destruct (CsrReadonly.write old 0x341);[|reflexivity].
  exact (BankDut.full d old H 57268 235484 57318 57319 57320 57321 57322 315 315 23 24 316 315 711 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) B Q).
Qed.
Lemma dut40 : capture csr40.
Proof.
  intros d old st H U T.
  destruct (controls d old H T) as [D S].
  pose proof (CsrReadonly.select d old H 57269 937 0x342
    ltac:(vm_compute;reflexivity) ltac:(lia)) as A.
  pose proof (tap_bit d old H 57254 302 524 ltac:(vm_compute;auto)) as E.
  pose proof (gate_and d old H 57271 306 234 57254 57269 _ _
    ltac:(vm_compute;reflexivity) E A) as B.
  change (PhysicalGuard.read d old 57271 (CsrReadonly.write old 0x342)) in B.
  pose proof (PhysicalPc.get d old H 235485 32 848 844 ltac:(vm_compute;auto)) as Q.
  pose proof (PhysicalPc.get d old H 57329 32 322 712 ltac:(vm_compute;auto)) as F.
  pose proof (LoadLogic.mux d old H 323785 358 140 32 57020 (CsrCause.payload 57007 57075) (node 235485) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) D (CsrCause.payload_good d old H 57007 57075 104 633 357 310 ltac:(vm_compute;auto) ltac:(vm_compute;auto)) Q) as Y.
  pose proof (LoadLogic.mux d old H 323784 359 98 32 57271 (node 57329) (node 323785) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) B F Y) as M.
  pose proof (CsrReadonly.sample d old H st 232768 32 235485 846 802 848 844 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) Q) as X.
  pose proof (CsrReadonly.sample d old H st 232781 32 323784 846 815 359 98 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) M) as Z0.
  cbn [post pre cs addr csr40 bank40]. rewrite X,Z0.
  destruct (CsrReadonly.write old 0x342);[|reflexivity].
  exact (BankDut.full d old H 57271 235485 57325 57326 57327 57328 57329 315 315 25 26 318 317 712 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) B Q).
Qed.
Lemma dut41 : capture csr41.
Proof.
  intros d old st H U T.
  destruct (controls d old H T) as [D S].
  pose proof (CsrReadonly.select d old H 57276 940 0x343
    ltac:(vm_compute;reflexivity) ltac:(lia)) as A.
  pose proof (tap_bit d old H 57254 302 524 ltac:(vm_compute;auto)) as E.
  pose proof (gate_and d old H 57277 306 237 57254 57276 _ _
    ltac:(vm_compute;reflexivity) E A) as B.
  change (PhysicalGuard.read d old 57277 (CsrReadonly.write old 0x343)) in B.
  pose proof (PhysicalPc.get d old H 235488 32 848 847 ltac:(vm_compute;auto)) as Q.
  pose proof (PhysicalPc.get d old H 57364 32 322 713 ltac:(vm_compute;auto)) as F.
  pose proof (LoadLogic.mux d old H 323656 346 67 32 57020 (node 57119) (node 235488) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) D (PhysicalPc.get d old H 57119 32 322 709 ltac:(vm_compute;auto)) Q) as Y.
  pose proof (LoadLogic.mux d old H 323655 348 242 32 57277 (node 57364) (node 323656) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) B F Y) as M.
  pose proof (CsrReadonly.sample d old H st 232779 32 235488 846 813 848 847 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) Q) as X.
  pose proof (CsrReadonly.sample d old H st 232792 32 323655 846 826 348 242 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) M) as Z0.
  cbn [post pre cs addr csr41 bank41]. rewrite X,Z0.
  destruct (CsrReadonly.write old 0x343);[|reflexivity].
  exact (BankDut.full d old H 57277 235488 57360 57361 57362 57363 57364 315 315 29 30 320 319 713 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) B Q).
Qed.
Lemma dut45 : capture csr45.
Proof.
  intros d old st H U T.
  destruct (controls d old H T) as [D S].
  pose proof (CsrReadonly.select d old H 57290 947 0x142
    ltac:(vm_compute;reflexivity) ltac:(lia)) as A.
  pose proof (tap_bit d old H 57254 302 524 ltac:(vm_compute;auto)) as E.
  pose proof (gate_and d old H 57292 306 244 57254 57290 _ _
    ltac:(vm_compute;reflexivity) E A) as B.
  change (PhysicalGuard.read d old 57292 (CsrReadonly.write old 0x142)) in B.
  pose proof (PhysicalPc.get d old H 235478 32 848 837 ltac:(vm_compute;auto)) as Q.
  pose proof (PhysicalPc.get d old H 57417 32 322 719 ltac:(vm_compute;auto)) as F.
  pose proof (LoadLogic.mux d old H 323565 357 309 32 57099 (CsrCause.payload 57008 57096) (node 235478) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S (CsrCause.payload_good d old H 57008 57096 108 88 356 167 ltac:(vm_compute;auto) ltac:(vm_compute;auto)) Q) as Y.
  pose proof (LoadLogic.mux d old H 323564 358 138 32 57292 (node 57417) (node 323565) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) B F Y) as M.
  pose proof (CsrReadonly.sample d old H st 232801 32 235478 846 835 848 837 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) Q) as X.
  pose proof (CsrReadonly.sample d old H st 232795 32 323564 846 829 358 138 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) M) as Z0.
  cbn [post pre cs addr csr45 bank45]. rewrite X,Z0.
  destruct (CsrReadonly.write old 0x142);[|reflexivity].
  exact (BankDut.full d old H 57292 235478 57413 57414 57415 57416 57417 316 316 46 47 6 5 719 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) B Q).
Qed.
Lemma dut47 : capture csr47.
Proof.
  intros d old st H U T.
  destruct (controls d old H T) as [D S].
  pose proof (CsrReadonly.select d old H 57286 945 0x141
    ltac:(vm_compute;reflexivity) ltac:(lia)) as A.
  pose proof (tap_bit d old H 57254 302 524 ltac:(vm_compute;auto)) as E.
  pose proof (gate_and d old H 57287 306 242 57254 57286 _ _
    ltac:(vm_compute;reflexivity) E A) as B.
  change (PhysicalGuard.read d old 57287 (CsrReadonly.write old 0x141)) in B.
  pose proof (PhysicalPc.get d old H 235476 32 848 835 ltac:(vm_compute;auto)) as Q.
  pose proof (PhysicalPc.get d old H 57403 32 322 717 ltac:(vm_compute;auto)) as F.
  pose proof (LoadLogic.mux d old H 323577 352 197 32 57099 (node 130106) (node 235476) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S (PhysicalPc.get d old H 130106 32 267 631 ltac:(vm_compute;auto)) Q) as Y.
  pose proof (LoadLogic.mux d old H 323576 355 272 32 57287 (node 57403) (node 323577) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) B F Y) as M.
  pose proof (CsrReadonly.sample d old H st 232802 32 235476 846 836 848 835 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) Q) as X.
  pose proof (CsrReadonly.sample d old H st 232796 32 323576 846 830 355 272 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) M) as Z0.
  cbn [post pre cs addr csr47 bank47]. rewrite X,Z0.
  destruct (CsrReadonly.write old 0x141);[|reflexivity].
  exact (BankDut.full d old H 57287 235476 57399 57400 57401 57402 57403 316 316 41 42 2 1 717 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) B Q).
Qed.
Lemma dut48 : capture csr48.
Proof.
  intros d old st H U T.
  destruct (controls d old H T) as [D S].
  pose proof (CsrReadonly.select d old H 57295 949 0x143
    ltac:(vm_compute;reflexivity) ltac:(lia)) as A.
  pose proof (tap_bit d old H 57254 302 524 ltac:(vm_compute;auto)) as E.
  pose proof (gate_and d old H 57296 306 246 57254 57295 _ _
    ltac:(vm_compute;reflexivity) E A) as B.
  change (PhysicalGuard.read d old 57296 (CsrReadonly.write old 0x143)) in B.
  pose proof (PhysicalPc.get d old H 235480 32 848 839 ltac:(vm_compute;auto)) as Q.
  pose proof (PhysicalPc.get d old H 57432 32 322 721 ltac:(vm_compute;auto)) as F.
  pose proof (LoadLogic.mux d old H 323464 352 196 32 57099 (node 57119) (node 235480) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S (PhysicalPc.get d old H 57119 32 322 709 ltac:(vm_compute;auto)) Q) as Y.
  pose proof (LoadLogic.mux d old H 323463 355 271 32 57296 (node 57432) (node 323464) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) B F Y) as M.
  pose proof (CsrReadonly.sample d old H st 232804 32 235480 846 838 848 839 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) Q) as X.
  pose proof (CsrReadonly.sample d old H st 232798 32 323463 846 832 355 271 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) M) as Z0.
  cbn [post pre cs addr csr48 bank48]. rewrite X,Z0.
  destruct (CsrReadonly.write old 0x143);[|reflexivity].
  exact (BankDut.full d old H 57296 235480 57427 57429 57430 57431 57432 316 316 51 52 10 9 721 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) B Q).
Qed.
Lemma captured j c : CsrNormalPins.lookup j = Some c -> capture c.
Proof.
  repeat first [discriminate|destruct j].
  all: intro E; inversion E;subst c.
  - exact dut39.
  - exact dut40.
  - exact dut41.
  - exact dut45.
  - exact dut47.
  - exact dut48.
Qed.
End CsrNormalDut.
