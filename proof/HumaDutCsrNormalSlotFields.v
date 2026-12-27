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
From Huma Require Import HumaDutArbBus HumaDutStqWrite HumaDutStqDataReg
  HumaDutCsrNormalBuffer HumaDutCsrNormalSlotMux.
Module CsrNormalSlotFields.
Import ArbBus StqWrite CsrNormalSlotMux.
Definition from_slot k w i := RV.Eqn k w true None
  (RV.resize w (tap_expr w (Tap 329598 257 (Some i) 744 740))).
Definition incoming st i w := cut (word st 16304) i w.
Definition lines st ex :=
  word ex 236685 = (if load st then incoming st 114 3 else word st 236685) /\
  word ex 236698 = (if load st then incoming st 118 1 else word st 236698) /\
  word ex 236687 = (if load st then incoming st 75 32 else word st 236687) /\
  word ex 236697 = (if load st then word st 333944 else word st 236697) /\
  word ex 236694 = (if load st then incoming st 19 7 else word st 236694) /\
  word ex 236693 = (if load st then incoming st 5 1 else word st 236693).
Section Circuit.
Variables d st a ex:State.
Hypothesis H:observed d st.
Hypothesis J:observed a st.
Hypothesis U:DutEdge.updates a st ex.
Hypothesis R:PhysicalGuard.read d st 2 true.
Lemma capture k w i n :
  row_at cells 849 n = Some (from_slot k w i) ->
  0 <= i -> 0 < w -> i+w<=257 -> (i+w<=26 \/ 58<=i) ->
  word ex k = cut (packet st) i w.
Proof.
  intros T I W B A.
  destruct (good_tap a st J w (Tap 329598 257 (Some i) 744 740) W
    ltac:(split;[vm_compute;auto|cbn [offset size];lia])) as [X Y].
  pose proof (U _ _ _ T eq_refl eq_refl _ (Pack.resize_same a st w _ _ W X Y)) as E.
  change (sfind k ex = value w (cut (word st 329598) i w)) in E.
  rewrite (shifted _ _ H R) in E.
  assert (V : word ex k = cut (val st outbus) i w) by (unfold word at 1;now rewrite E).
  rewrite V. change (cut (parts (cut (word st 52781) 58 199)
    (parts (word st 52782) (cut (word st 52781) 0 26) 32 26) 199 58) i w = cut (packet st) i w).
  rewrite (chosen _ _ H),cut_split by lia.
  destruct (i <? 58) eqn:G.
  - apply Z.ltb_lt in G. rewrite cut_split by lia. match goal with |- context [i <? ?n] => rewrite (proj2 (Z.ltb_lt i n) ltac:(lia)) end.
    rewrite StqDataReg.nested by lia. now rewrite Z.add_0_l.
  - apply Z.ltb_ge in G. rewrite StqDataReg.nested by lia. now replace (58+(i-58)) with i by lia.
Qed.
Lemma selected k w i n y :
  row_at cells 849 n = Some (from_slot k w i) ->
  0 <= i -> 0 < w -> i+w<=257 -> (i+w<=26 \/ 58<=i) ->
  field prior i w = Some (Some (Tap k w None 849 n)) ->
  cut (val st fresh) i w = y ->
  word ex k = (if load st then y else word st k).
Proof.
  intros T I W B A F D. rewrite (capture k w i n T I W B A). unfold packet.
  destruct (load st);[exact D|]. exact (slice d st prior _ _ _ H valid_prior I W B F).
Qed.
Lemma fresh_part i w j :
  26<=i -> 0<w -> i+w<=108 -> j=i+12 ->
  cut (val st fresh) i w = incoming st j w.
Proof.
  intros I W B ->.
  cbv [fresh val width pin sub].
  rewrite cut_split by lia. match goal with |- context [i <? ?n] => rewrite (proj2 (Z.ltb_lt i n) ltac:(lia)) end.
  rewrite cut_split by lia. match goal with |- context [i <? ?n] => rewrite (proj2 (Z.ltb_lt i n) ltac:(lia)) end.
  rewrite cut_split by lia. match goal with |- context [i <? ?n] => rewrite (proj2 (Z.ltb_lt i n) ltac:(lia)) end.
  rewrite cut_split by lia. rewrite (proj2 (Z.ltb_ge i 26) ltac:(lia)).
  change (cut (cut (word st 16304) 38 82) (i-26) w = incoming st (i+12) w).
  rewrite StqDataReg.nested by lia. now replace (38+(i-26)) with (i+12) by lia.
Qed.
Lemma result : lines st ex.
Proof.
  unfold lines. repeat split.
  - apply (selected 236685 3 102 713);[vm_compute;reflexivity|lia|lia|lia|lia|vm_compute;reflexivity|].
    apply fresh_part;lia.
  - apply (selected 236698 1 106 726);[vm_compute;reflexivity|lia|lia|lia|lia|vm_compute;reflexivity|].
    apply fresh_part;lia.
  - apply (selected 236687 32 63 715);[vm_compute;reflexivity|lia|lia|lia|lia|vm_compute;reflexivity|].
    apply fresh_part;lia.
  - apply (selected 236697 32 152 725);[vm_compute;reflexivity|lia|lia|lia|lia|vm_compute;reflexivity|].
    exact (slice d st fresh 152 32 (Some (Tap 333944 32 None 650 789)) H valid_fresh
      ltac:(lia) ltac:(lia) ltac:(change (152+32<=257);lia) ltac:(vm_compute;reflexivity)).
  - apply (selected 236694 7 19 722);[vm_compute;reflexivity|lia|lia|lia|lia|vm_compute;reflexivity|].
    cbv [fresh val width pin sub]. repeat (rewrite cut_split by lia;cbn [Z.ltb Z.compare Pos.compare Pos.compare_cont]).
    change (cut (cut (word st 16304) 0 26) 19 7 = incoming st 19 7). apply StqDataReg.nested;lia.
  - apply (selected 236693 1 5 721);[vm_compute;reflexivity|lia|lia|lia|lia|vm_compute;reflexivity|].
    cbv [fresh val width pin sub]. repeat (rewrite cut_split by lia;cbn [Z.ltb Z.compare Pos.compare Pos.compare_cont]).
    change (cut (cut (word st 16304) 0 26) 5 1 = incoming st 5 1). apply StqDataReg.nested;lia.
Qed.
End Circuit.
End CsrNormalSlotFields.
