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
From Huma Require Import HumaDutCsrNormalStep HumaDutCsrNormalDut HumaDutCsrNormalAlias
  HumaDutCsrNormalInject HumaDutCsrNormalMasks HumaDutModeEvent HumaDutSeqDecode
  HumaDutStatusRef HumaDutStatusBits.
From Huma Require Import HumaDutCsrNormalSkip HumaDutCsrNormalReadTail HumaDutArbBus.
Module CsrNormalReadHead.
Definition wide e := join 64 32 (RV.lit 32 0) e.
Definition part i := ArbBus.Wire 1 (Tap 232772 32 (Some i) 846 806).
Definition delegation := let pair := ArbBus.Cat in let z := ArbBus.Zero in
  pair (pair (z 54) (pair (part 9) (z 3))) (pair (pair (part 5) (z 3)) (pair (part 1) (z 1))).
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma widen e x : good d st 32 e x -> good d st 64 (wide e) x.
Proof.
  intros [B Y]. split;[lia|].
  pose proof (join_value d st 32 32 (RV.lit 32 0) e 0 x ltac:(lia) ltac:(lia) eq_refl Y) as U.
  unfold parts in U. rewrite Z.mod_0_l,Z.shiftl_0_l,Z.lor_0_l,(Z.mod_small _ _ B) in U by lia.
  exact U.
Qed.
Definition raw :=
  if 349 =? word st 216475 then 0 else
  if 771 =? word st 216475 then word st 232772 else
  if 770 =? word st 216475 then word st 232769 else
  if 333 =? word st 216475 then 0 else
  if 384 =? word st 216475 then word st 232800 else
  if 324 =? word st 216475 then word st 232774 else
  if 323 =? word st 216475 then word st 232804 else
  if 322 =? word st 216475 then word st 232801 else
  if 321 =? word st 216475 then word st 232802 else
  if 320 =? word st 216475 then word st 232803 else
  if 288 =? word st 216475 then 0 else
  if 266 =? word st 216475 then 0 else
  if 262 =? word st 216475 then 0 else
  if 261 =? word st 216475 then word st 232805 else
  if 260 =? word st 216475 then word st 232773 else
  if 256 =? word st 216475 then word st 232778 else
  word st 69289.
Definition mask :=
  if 349 =? word st 216475 then 4294967295 else
  if 771 =? word st 216475 then 4294967295 else
  if 770 =? word st 216475 then 4294967295 else
  if 333 =? word st 216475 then 4294967295 else
  if 384 =? word st 216475 then 4294967295 else
  if 324 =? word st 216475 then ArbBus.val st delegation else
  if 323 =? word st 216475 then 4294967295 else
  if 322 =? word st 216475 then 4294967295 else
  if 321 =? word st 216475 then 4294967294 else
  if 320 =? word st 216475 then 4294967295 else
  if 288 =? word st 216475 then 4294967295 else
  if 266 =? word st 216475 then 4294967295 else
  if 262 =? word st 216475 then 4294967295 else
  if 261 =? word st 216475 then 4294967295 else
  if 260 =? word st 216475 then ArbBus.val st delegation else
  if 256 =? word st 216475 then 9223372049740587298 else
  word st 72277.
Lemma head : good d st 32 (node 69498) raw /\ good d st 64 (node 72475) mask.
Proof.
  assert (Y69289 : good d st 32 (node 69289) (word st 69289)) by
    exact (PhysicalPc.get _ _ H 69289 32 817 130 ltac:(vm_compute;auto)).
  assert (N72277 : good d st 64 (wide (node 72277)) (word st 72277)) by
    exact (widen (node 72277) _ (PhysicalPc.get _ _ H 72277 32 817 131 ltac:(vm_compute;auto))).
  assert (Z0:good d st 32 (RV.lit 32 0) 0) by (split;[lia|reflexivity]).
  assert (D:good d st 64 (ArbBus.expr delegation) (ArbBus.val st delegation)) by
    exact (ArbBus.evaluate _ _ delegation H ltac:(vm_compute;repeat constructor;discriminate)).
  assert (U:good d st 64 (RV.lit 64 4294967295) 4294967295) by (split;[lia|reflexivity]).
  assert (E:good d st 64 (RV.lit 64 4294967294) 4294967294) by (split;[lia|reflexivity]).
  assert (S0:good d st 64 (RV.lit 64 9223372049740587298) 9223372049740587298) by (split;[lia|reflexivity]).
  pose proof (CsrNormalSkip.select d st 223230 491 366 256 H ltac:(vm_compute;reflexivity) ltac:(lia)) as S223230.
  pose proof (mux d st H 69302 817 222 32 223230 (node 232778) (node 69289) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S223230 (PhysicalPc.get _ _ H 232778 32 846 812 ltac:(vm_compute;auto)) Y69289) as Y69302.
  pose proof (mux d st H 72291 817 223 64 223230 (RV.lit 64 9223372049740587298) (wide (node 72277)) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S223230 S0 N72277) as N72291.
  pose proof (CsrNormalSkip.select d st 223222 491 365 260 H ltac:(vm_compute;reflexivity) ltac:(lia)) as S223222.
  pose proof (mux d st H 69315 817 310 32 223222 (node 232773) (node 69302) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S223222 (PhysicalPc.get _ _ H 232773 32 846 807 ltac:(vm_compute;auto)) Y69302) as Y69315.
  pose proof (mux d st H 72304 817 311 64 223222 (ArbBus.expr delegation) (node 72291) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S223222 D N72291) as N72304.
  pose proof (CsrNormalSkip.select d st 223221 491 364 261 H ltac:(vm_compute;reflexivity) ltac:(lia)) as S223221.
  pose proof (mux d st H 69328 817 394 32 223221 (node 232805) (node 69315) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S223221 (PhysicalPc.get _ _ H 232805 32 846 839 ltac:(vm_compute;auto)) Y69315) as Y69328.
  pose proof (mux d st H 72317 817 395 64 223221 (RV.lit 64 4294967295) (node 72304) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S223221 U N72304) as N72317.
  pose proof (CsrNormalSkip.select d st 223218 491 363 262 H ltac:(vm_compute;reflexivity) ltac:(lia)) as S223218.
  pose proof (mux d st H 69341 817 479 32 223218 (RV.lit 32 0) (node 69328) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S223218 Z0 Y69328) as Y69341.
  pose proof (mux d st H 72330 817 480 64 223218 (RV.lit 64 4294967295) (node 72317) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S223218 U N72317) as N72330.
  pose proof (CsrNormalSkip.select d st 223215 491 362 266 H ltac:(vm_compute;reflexivity) ltac:(lia)) as S223215.
  pose proof (mux d st H 69354 817 565 32 223215 (RV.lit 32 0) (node 69341) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S223215 Z0 Y69341) as Y69354.
  pose proof (mux d st H 72343 817 566 64 223215 (RV.lit 64 4294967295) (node 72330) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S223215 U N72330) as N72343.
  pose proof (CsrNormalSkip.select d st 223212 491 361 288 H ltac:(vm_compute;reflexivity) ltac:(lia)) as S223212.
  pose proof (mux d st H 69367 817 648 32 223212 (RV.lit 32 0) (node 69354) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S223212 Z0 Y69354) as Y69367.
  pose proof (mux d st H 72356 817 649 64 223212 (RV.lit 64 4294967295) (node 72343) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S223212 U N72343) as N72356.
  pose proof (CsrNormalSkip.select d st 223211 491 360 320 H ltac:(vm_compute;reflexivity) ltac:(lia)) as S223211.
  pose proof (mux d st H 69380 817 730 32 223211 (node 232803) (node 69367) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S223211 (PhysicalPc.get _ _ H 232803 32 846 837 ltac:(vm_compute;auto)) Y69367) as Y69380.
  pose proof (mux d st H 72369 817 731 64 223211 (RV.lit 64 4294967295) (node 72356) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S223211 U N72356) as N72369.
  pose proof (CsrNormalSkip.select d st 223203 491 359 321 H ltac:(vm_compute;reflexivity) ltac:(lia)) as S223203.
  pose proof (mux d st H 69393 817 813 32 223203 (node 232802) (node 69380) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S223203 (PhysicalPc.get _ _ H 232802 32 846 836 ltac:(vm_compute;auto)) Y69380) as Y69393.
  pose proof (mux d st H 72382 817 814 64 223203 (RV.lit 64 4294967294) (node 72369) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S223203 E N72369) as N72382.
  pose proof (CsrNormalSkip.select d st 223201 491 358 322 H ltac:(vm_compute;reflexivity) ltac:(lia)) as S223201.
  pose proof (mux d st H 69406 817 977 32 223201 (node 232801) (node 69393) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S223201 (PhysicalPc.get _ _ H 232801 32 846 835 ltac:(vm_compute;auto)) Y69393) as Y69406.
  pose proof (mux d st H 72395 817 978 64 223201 (RV.lit 64 4294967295) (node 72382) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S223201 U N72382) as N72395.
  pose proof (CsrNormalSkip.select d st 223200 491 357 323 H ltac:(vm_compute;reflexivity) ltac:(lia)) as S223200.
  pose proof (mux d st H 69419 818 155 32 223200 (node 232804) (node 69406) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S223200 (PhysicalPc.get _ _ H 232804 32 846 838 ltac:(vm_compute;auto)) Y69406) as Y69419.
  pose proof (mux d st H 72408 818 156 64 223200 (RV.lit 64 4294967295) (node 72395) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S223200 U N72395) as N72408.
  pose proof (CsrNormalSkip.select d st 223196 491 356 324 H ltac:(vm_compute;reflexivity) ltac:(lia)) as S223196.
  pose proof (mux d st H 69432 818 448 32 223196 (node 232774) (node 69419) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S223196 (PhysicalPc.get _ _ H 232774 32 846 808 ltac:(vm_compute;auto)) Y69419) as Y69432.
  pose proof (mux d st H 72421 818 449 64 223196 (ArbBus.expr delegation) (node 72408) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S223196 D N72408) as N72421.
  pose proof (CsrNormalSkip.select d st 223193 491 355 384 H ltac:(vm_compute;reflexivity) ltac:(lia)) as S223193.
  pose proof (mux d st H 69445 818 762 32 223193 (node 232800) (node 69432) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S223193 (PhysicalPc.get _ _ H 232800 32 846 834 ltac:(vm_compute;auto)) Y69432) as Y69445.
  pose proof (mux d st H 72434 818 763 64 223193 (RV.lit 64 4294967295) (node 72421) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S223193 U N72421) as N72434.
  pose proof (CsrNormalSkip.select d st 223191 491 354 333 H ltac:(vm_compute;reflexivity) ltac:(lia)) as S223191.
  pose proof (mux d st H 69458 818 934 32 223191 (RV.lit 32 0) (node 69445) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S223191 Z0 Y69445) as Y69458.
  pose proof (mux d st H 72447 818 935 64 223191 (RV.lit 64 4294967295) (node 72434) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S223191 U N72434) as N72447.
  pose proof (CsrNormalSkip.select d st 223187 491 353 770 H ltac:(vm_compute;reflexivity) ltac:(lia)) as S223187.
  pose proof (mux d st H 69472 819 112 32 223187 (node 232769) (node 69458) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S223187 (PhysicalPc.get _ _ H 232769 32 846 803 ltac:(vm_compute;auto)) Y69458) as Y69472.
  pose proof (mux d st H 72460 819 113 64 223187 (RV.lit 64 4294967295) (node 72447) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S223187 U N72447) as N72460.
  pose proof (CsrNormalSkip.select d st 223181 491 352 771 H ltac:(vm_compute;reflexivity) ltac:(lia)) as S223181.
  pose proof (mux d st H 69485 819 263 32 223181 (node 232772) (node 69472) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S223181 (PhysicalPc.get _ _ H 232772 32 846 806 ltac:(vm_compute;auto)) Y69472) as Y69485.
  pose proof (mux d st H 72471 819 264 64 223181 (RV.lit 64 4294967295) (node 72460) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S223181 U N72460) as N72471.
  pose proof (CsrNormalSkip.select d st 223303 491 367 349 H ltac:(vm_compute;reflexivity) ltac:(lia)) as S223303.
  pose proof (mux d st H 69498 819 414 32 223303 (RV.lit 32 0) (node 69485) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S223303 Z0 Y69485) as Y69498.
  pose proof (mux d st H 72475 819 415 64 223303 (RV.lit 64 4294967295) (node 72471) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S223303 U N72471) as N72475.
  exact (conj Y69498 N72475).
Qed.
End Circuit.
End CsrNormalReadHead.
