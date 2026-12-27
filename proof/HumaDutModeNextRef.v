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
From Huma Require Import HumaDutModeDut HumaDutModeTrace HumaDutModeRef HumaDutModeEvent
  HumaDutFetchLine HumaDutNpcFetch HumaDutPriority HumaDutLdStep.
Import ModeDut ModeEvent.
From Huma Require Import HumaDutModeStep.
Module ModeNextRef.
Definition cause st := word st 224223.
Definition delegated m mask c := (m <? 3) && TrapCases.fired mask c.
Lemma shr d st : observed d st ->
  word st 66468 = Z.shiftr (word st 232769) (cause st).
Proof.
  intro H.
  destruct (PhysicalPc.get _ _ H 232769 32 846 803 ltac:(vm_compute;auto)) as [N M].
  destruct (PhysicalPc.get _ _ H 224223 5 834 178 ltac:(vm_compute;auto)) as [W X].
  apply (CsrWrite.same d st 66468 _). split.
  - unfold cause. rewrite Z.shiftr_div_pow2 by lia.
    assert (T : 0 < 2^word st 224223) by (apply Z.pow_pos_nonneg;lia).
    split; [apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia].
  - apply (compute _ _ H 66468 32 834 539 (VExprBinOp VBinShr (node 232769) (node 224223))
      _ ltac:(vm_compute;reflexivity)).
    apply Pack.resize_same; [lia| |].
    + unfold cause. rewrite Z.shiftr_div_pow2 by lia.
      assert (T : 0 < 2^word st 224223) by (apply Z.pow_pos_nonneg;lia).
      split; [apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia].
    + unfold ev,node. cbn [evalExpr]. unfold rd in M,X. rewrite M,X.
      change (value 32 (Z.shiftr (word st 232769 mod 2^32) (word st 224223 mod 2^5)) =
        value 32 (Z.shiftr (word st 232769) (cause st))).
      now rewrite (Z.mod_small _ _ N), (Z.mod_small _ _ W).
Qed.
Lemma reference d st : observed d st ->
  flag st 66481 = delegated (word st 232776) (word st 232769) (cause st).
Proof.
  intro H.
  destruct (PhysicalPc.get _ _ H 232776 2 846 810 ltac:(vm_compute;auto)) as [D Y].
  change (0 <= word st 232776 < 4) in D. unfold rd in Y.
  assert (M : PhysicalGuard.read d st 208516 (word st 232776 <? 3)).
  { apply (compute _ _ H 208516 1 11 66 (VExprBinOp VBinLt (node 232776) (RV.lit 2 3)) _ ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite Y.
    assert (word st 232776=0 \/ word st 232776=1 \/ word st 232776=2 \/ word st 232776=3)
      as [-> | [-> | [-> | ->]]] by lia;reflexivity. }
  pose proof (RobFlags.bit_at d st H (Tap 66468 32 (Some 0) 834 539)
      ltac:(vm_compute;repeat constructor;discriminate)) as Q.
  pose proof (TrapLogic.band d st H 66481 835 245 (node 208516)
    (tap_expr 1 (Tap 66468 32 (Some 0) 834 539)) _ _ ltac:(vm_compute;reflexivity) M Q) as G.
  rewrite (ReadRoute.bit_value _ _ _ _ G). unfold delegated,TrapCases.fired.
  cbn [pick key offset]. rewrite (shr _ _ H).
  assert (C : 0<=cause st) by exact (proj1 (proj1 (PhysicalPc.get _ _ H 224223 5 834 178 ltac:(vm_compute;auto)))).
  rewrite !bitSlice_alt by lia. unfold bitSlice'. rewrite Z.shiftr_div_pow2 by lia.
  rewrite Z.pow_0_r,Z.div_1_r. replace (cause st+1-cause st) with 1 by lia. reflexivity.
Qed.
Lemma trace start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  flag st 66481 = delegated (TrapLogic.mode old) (word old 235492) (cause st).
Proof.
  intros L old st. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (DutEdge.at_edge _ _ _ _ L) as [u [F U]].
  pose proof (EdgeRetire.capture _ _ _ 232769 32 235492 846 803 848 851 F U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)) as Q.
  pose proof (proj1 (ModeTrace.captured _ _ _ _ L)) as P. fold old st in Q,P.
  rewrite (reference d st H),P. unfold word. now rewrite Q.
Qed.
End ModeNextRef.
