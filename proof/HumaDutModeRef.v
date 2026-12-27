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
From Huma Require Import HumaDutPc HumaDutInput HumaDutSeqDecode.
From Huma Require Import HumaDutModeDut HumaDutFetchLine HumaDutNpcFetch.
Import ModeDut.
Module ModeRef.
Definition delegate st := TrapLogic.bit_set st (Tap 224307 12 (Some 0) 156 944).
Definition return_m := Tap 232778 32 (Some 11) 846 812.
Definition return_s := Tap 232778 32 (Some 8) 846 812.
Definition restore st x :=
  if (0x30200073 =? x) && flag st 74209 then pick st 2 return_m
  else if (0x10200073 =? x) && negb (flag st 73420) then pick st 1 return_s
  else word st 232776.
Definition result st x :=
  if flag st 208728 then (if delegate st then 1 else 3)
  else if flag st 99521 then (if flag st 66481 then 1 else 3)
  else if flag st 209125 then restore st x else word st 232776.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st 2).
Lemma returns : G (node 74232) (restore st (word st 209152)).
Proof.
  destruct (PhysicalPc.get _ _ H 209152 32 197 62 ltac:(vm_compute;auto)) as [D X].
  pose proof (SeqDecode.match32 d st H 209472 198 120 0x30200073 (node 209152) _
    ltac:(vm_compute;reflexivity) X ltac:(lia) D) as M.
  pose proof (SeqDecode.match32 d st H 209487 198 121 0x10200073 (node 209152) _
    ltac:(vm_compute;reflexivity) X ltac:(lia) D) as S.
  pose proof (tap_bit _ _ H 74209 11 65 ltac:(vm_compute;auto)) as m.
  pose proof (tap_bit _ _ H 73420 94 948 ltac:(vm_compute;auto)) as s.
  pose proof (one_bit _ _ H return_s ltac:(vm_compute;repeat constructor;discriminate)) as B.
  pose proof (good_tap _ _ H 2 return_m ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as A.
  pose proof (get2 _ _ H 232776 846 810 ltac:(vm_compute;auto)) as Q.
  pose proof (LoadLogic.mux d st H 73369 104 721 2 73420 (node 232776) (expand return_s)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) s Q B) as R.
  pose proof (LoadLogic.mux d st H 73436 217 144 2 209487 (node 73369) (node 232776)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) S R Q) as U.
  pose proof (LoadLogic.mux d st H 74162 221 664 2 74209 (tap_expr 2 return_m) (node 73436)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) m A U) as V.
  pose proof (LoadLogic.mux d st H 74232 246 98 2 209472 (node 74162) (node 73436)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) M V U) as W.
  unfold restore. revert W. destruct (0x30200073 =? word st 209152),(0x10200073 =? word st 209152),
    (flag st 74209),(flag st 73420);exact (fun t => t).
Qed.
Lemma decode : PhysicalGuard.active st ->
  DutTrace.signal st 100464 2 (result st (word st 209152)).
Proof.
  intros [Act _].
  pose proof (get2 _ _ H 232776 846 810 ltac:(vm_compute;auto)) as Q.
  pose proof (tap_bit _ _ H 209125 191 81 ltac:(vm_compute;auto)) as F.
  pose proof (tap_bit _ _ H 99521 831 429 ltac:(vm_compute;auto)) as E.
  pose proof (tap_bit _ _ H 66481 835 245 ltac:(vm_compute;auto)) as D.
  pose proof (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)) as I.
  pose proof (RobFlags.bit_at d st H (Tap 224307 12 (Some 0) 156 944)
    ltac:(vm_compute;repeat constructor;discriminate)) as J.
  assert (One:G (RV.lit 2 1) 1) by (split;[cbn;lia|reflexivity]).
  assert (Three:G (RV.lit 2 3) 3) by (split;[cbn;lia|reflexivity]).
  assert (Y : G (node 224450) (if delegate st then 1 else 3)).
  { split;[destruct (delegate st);cbn;lia|].
    apply (compute _ _ H 224450 2 160 19 (VExprCond (tap_expr 1 (Tap 224307 12 (Some 0) 156 944))
      (RV.lit 2 1) (RV.lit 2 3)) _ ltac:(vm_compute;reflexivity)).
    unfold ev,RV.resize,RV.cast in *. cbn [evalExpr]. rewrite J.
    unfold delegate,TrapLogic.bit_set. destruct (_ =? _);reflexivity. }
  pose proof (LoadLogic.mux d st H 99511 835 683 2 66481 (RV.lit 2 1) (RV.lit 2 3)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) D One Three) as S.
  pose proof (LoadLogic.mux d st H 99288 247 365 2 209125 (node 74232) (node 232776)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) F returns Q) as R.
  pose proof (LoadLogic.mux d st H 99522 836 201 2 99521 (node 99511) (node 99288)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) E S R) as A.
  pose proof (LoadLogic.mux d st H 99878 836 698 2 104581 (node 99522) (node 232776)
    true _ _ ltac:(vm_compute;reflexivity) ltac:(lia)
    (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) Act) A Q) as X.
  destruct (LoadLogic.mux d st H 100464 837 287 2 208728 (node 224450) (node 99878)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) I Y X) as [P V].
  split;[exact P|]. rewrite <- (proj1 (typed _ _ H 837 287 100464 2 ltac:(vm_compute;auto))). exact V.
Qed.
End Run.
End ModeRef.
