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
Module ModeDut.
Definition small k p n := Tap k 32 (Some n) 848 p.
Definition mpp := small 235490 849 11.
Definition spp := small 235490 849 8.
Definition expand t := join 2 1 (RV.lit 1 0) (tap_expr 1 t).
Definition next_mode st :=
  if flag st 57020 then 3 else if flag st 57029 then 1
  else if TrapLogic.selected st 2 then pick st 2 mpp
  else if TrapLogic.selected st 3 then pick st 1 spp
  else TrapLogic.mode st.
Section Drive.
Variables d st : State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Local Notation G := (good d st 2).
Lemma get2 k p n : located p n k 2 -> G (node k) (word st k).
Proof. exact (PhysicalPc.get _ _ H k 2 p n). Qed.
Lemma value2 k x : G (node k) x -> word st k = x.
Proof.
  intros [_ X]. unfold ev,node in X. cbn [evalExpr] in X.
  unfold wfind,declfind in X. cbn [hpos] in X. destruct (haccessO d k);[|discriminate X].
  change (sfind k st = value 2 x) in X. unfold word. now rewrite X.
Qed.
Lemma one_bit t : proper 1 t -> G (expand t) (pick st 1 t).
Proof.
  intro T. destruct (good_tap _ _ H 1 t ltac:(lia) T) as [N X].
  pose proof (join_value d st 1 1 (RV.lit 1 0) _ 0 _ ltac:(lia) ltac:(lia) eq_refl X) as Y.
  change (0<=pick st 1 t<2) in N. unfold parts in Y.
  split;[change (0<=pick st 1 t<4);lia|]. unfold expand.
  destruct (Z.eq_dec (pick st 1 t) 0) as [A|A];[rewrite A in Y |- *|assert (K:pick st 1 t=1) by lia;rewrite K in Y |- *];exact Y.
Qed.
Lemma controls :
  B 57099 (flag st 57029 && negb (flag st 57020)) /\
  B 57101 (TrapLogic.selected st 2 && negb (flag st 57100)) /\
  B 57105 (TrapLogic.selected st 3 && negb (flag st 57100) && negb (TrapLogic.selected st 2)).
Proof.
  pose proof (tap_bit _ _ H 57020 343 16 ltac:(vm_compute;auto)) as M.
  pose proof (tap_bit _ _ H 57029 339 166 ltac:(vm_compute;auto)) as S.
  pose proof (tap_bit _ _ H 57100 346 62 ltac:(vm_compute;auto)) as T.
  pose proof (gate_neg _ _ H 57098 346 61 57020 _ ltac:(vm_compute;reflexivity) M) as U.
  pose proof (gate_neg _ _ H 57102 348 240 57100 _ ltac:(vm_compute;reflexivity) T) as V.
  pose proof (RobFlags.bit_at _ _ H (TrapLogic.event 2) ltac:(vm_compute;repeat constructor;discriminate)) as X.
  pose proof (RobFlags.bit_at _ _ H (TrapLogic.event 3) ltac:(vm_compute;repeat constructor;discriminate)) as Y.
  pose proof (TrapLogic.band _ _ H 57103 352 199 (tap_expr 1 (TrapLogic.event 3)) (node 57102)
    _ _ ltac:(vm_compute;reflexivity) Y V) as Z.
  pose proof (TrapLogic.inv _ _ H 57104 302 522 (tap_expr 1 (TrapLogic.event 2)) _
    ltac:(vm_compute;reflexivity) X) as W.
  split;[exact (gate_and _ _ H 57099 348 239 57029 57098 _ _ ltac:(vm_compute;reflexivity) S U)|].
  split;[exact (TrapLogic.band _ _ H 57101 352 198 (tap_expr 1 (TrapLogic.event 2)) (node 57102)
    _ _ ltac:(vm_compute;reflexivity) X V)|].
  exact (gate_and _ _ H 57105 355 276 57103 57104 _ _ ltac:(vm_compute;reflexivity) Z W).
Qed.
Lemma path a b c e f :
  G (node 379676) a -> G (node 379677) b -> G (node 379678) c ->
  G (node 379679) e -> G (node 379680) f ->
  (exists y, G (node 379681) y) ->
  word st 323846 = next_mode st.
Proof.
  intros A B0 C E F Inp.
  destruct Inp as [y Y]. destruct controls as [S [U V]].
  pose proof (tap_bit _ _ H 57020 343 16 ltac:(vm_compute;auto)) as M.
  pose proof (tap_bit _ _ H 57029 339 166 ltac:(vm_compute;auto)) as R.
  pose proof (ReadRoute.bit_value _ _ _ _
    (gate_or _ _ H 57100 346 62 57020 57029 _ _ ltac:(vm_compute;reflexivity) M R)) as T.
  rewrite T in U,V.
  pose proof (one_bit spp ltac:(vm_compute;repeat constructor;discriminate)) as P.
  pose proof (get2 235493 848 852 ltac:(vm_compute;auto)) as Q.
  pose proof (good_tap _ _ H 2 mpp ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as W.
  assert (One:G (RV.lit 2 1) 1) by (split;[cbn;lia|reflexivity]).
  assert (Three:G (RV.lit 2 3) 3) by (split;[cbn;lia|reflexivity]).
  pose proof (LoadLogic.mux d st H 323836 356 164 2 57105 (expand spp) (node 235493)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) V P Q) as X323836.
  pose proof (LoadLogic.mux d st H 323837 357 307 2 57101 (node 379676) (node 323836)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) U A X323836) as X323837.
  pose proof (LoadLogic.mux d st H 323838 358 136 2 57099 (node 379677) (node 323837)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) S B0 X323837) as X323838.
  pose proof (LoadLogic.mux d st H 323839 359 95 2 57020 (node 379678) (node 323838)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) M C X323838) as X323839.
  pose proof (LoadLogic.mux d st H 323840 360 95 2 57101 (tap_expr 2 mpp) (node 323839)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) U W X323839) as X323840.
  pose proof (LoadLogic.mux d st H 323841 360 462 2 57099 (node 379679) (node 323840)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) S E X323840) as X323841.
  pose proof (LoadLogic.mux d st H 323842 365 128 2 57020 (node 379680) (node 323841)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) M F X323841) as X323842.
  pose proof (LoadLogic.mux d st H 323843 378 31 2 57099 (RV.lit 2 1) (node 323842)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) S One X323842) as X323843.
  pose proof (LoadLogic.mux d st H 323844 380 152 2 57020 (node 379681) (node 323843)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) M Y X323843) as X323844.
  pose proof (LoadLogic.mux d st H 323846 381 584 2 57020 (RV.lit 2 3) (node 323844)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) M Three X323844) as X323846.
  rewrite (value2 _ _ X323846). unfold next_mode.
  destruct (flag st 57020),(flag st 57029),(TrapLogic.selected st 2),(TrapLogic.selected st 3);reflexivity.
Qed.
End Drive.
End ModeDut.
