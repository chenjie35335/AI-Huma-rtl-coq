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
From Huma Require Import HumaDutModeDut HumaDutModeTrace HumaDutModeRef HumaDutNpcRob.
Import ModeDut.
From Huma Require Import HumaDutWbBase HumaDutRedirect HumaDutModePolicy HumaDutSeqTotal HumaDutNpc.
Module Vector.
Definition tv st := if flag st 57020 then word st 235475 else word st 235477.
Definition direct st := tv st mod 4 = 0.
Lemma low x : x mod 4 = 0 -> bitSlice x 0 1 = 0.
Proof.
  intro A. rewrite bitSlice_alt by lia. unfold bitSlice'.
  change (x/1 mod 2 = 0). rewrite Z.div_1_r, <- (Z.mod_mod_divide x 4 2) by (exists 2;reflexivity).
  rewrite A. reflexivity.
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H : observed d st.
Lemma fixed k p n a b pa na pb nb g pg ng t pt nt :
  row_at cells p n = Some (assignment k 32 (VExprCond (node g) (node t) (node a))) ->
  row_at cells pg ng = Some (eqn g (VExprBinOp VBinLAnd (tap_expr 1 (Tap a 32 (Some 0) pa na)) (node b))) ->
  located pa na a 32 -> located pb nb b 1 -> located pt nt t 32 ->
  word st a mod 4 = 0 -> word st k = word st a.
Proof.
  intros R Q A B T M.
  assert (P : proper 1 (Tap a 32 (Some 0) pa na)).
  { unfold proper. cbn [key size offset page index]. repeat split;try assumption;try lia. }
  pose proof (RobFlags.bit_at _ _ H _ P) as X.
  change (pick st 1 (Tap a 32 (Some 0) pa na)) with (bitSlice (word st a) 0 1) in X. rewrite (low _ M) in X.
  pose proof (tap_bit _ _ H _ _ _ B) as Y.
  assert (G : PhysicalGuard.read d st g false).
  { apply (compute _ _ H _ _ _ _ _ _ Q). unfold ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits].
    unfold PhysicalGuard.read in Y. rewrite X. unfold node. cbn [evalExpr]. rewrite Y.
    destruct (flag st b);reflexivity. }
  pose proof (proj2 (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ R ltac:(lia) G
    (PhysicalPc.get _ _ H _ _ _ _ T) (PhysicalPc.get _ _ H _ _ _ _ A))) as U.
  unfold word at 1. now rewrite (WbBase.observed_pin _ _ _ _ _ U).
Qed.
Lemma direct_target : direct st -> Redirect.vector st = tv st.
Proof.
  unfold direct,tv,Redirect.vector. destruct (flag st 57020).
  - apply (fixed 57108 359 97 235475 57007 848 834 104 633 57107 108 89 57106 358 139);vm_compute;auto.
  - apply (fixed 57112 358 137 235477 57008 848 836 108 88 57111 114 776 57110 357 308);vm_compute;auto.
Qed.
End Circuit.
Lemma captured start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  word st 232780 = word old 235475 /\ word st 232805 = word old 235477.
Proof.
  intros L old st. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  split.
  - unfold word,st,old. now rewrite (EdgeRetire.capture _ _ _ 232780 32 235475 846 814 848 834 H U
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)).
  - unfold word,st,old. now rewrite (EdgeRetire.capture _ _ _ 232805 32 235477 846 839 848 836 H U
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)).
Qed.
Lemma choose d st c b x y :
  ev d st c = value 1 (Z.b2z b) ->
  rd d st 232805 = value 32 x -> rd d st 232780 = value 32 y ->
  ev d st (VExprCond c (node 232805) (node 232780)) = value 32 (if b then x else y).
Proof.
  intros B X Y. unfold ev,node. cbn [evalExpr]. unfold ev in B. unfold rd in X,Y.
  rewrite B,X,Y. destruct b;reflexivity.
Qed.
Lemma shared start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  (flag old 57020 = negb (flag st 66481) -> word st 99489 = tv old) /\
  (flag old 57020 = negb (ModeRef.delegate st) -> word st 224331 = tv old).
Proof.
  intros L old st. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (captured _ _ _ _ L) as [M S]. fold old st in M,S.
  pose proof (PhysicalPc.get d st H 232805 32 846 839 ltac:(vm_compute;auto)) as X.
  pose proof (PhysicalPc.get d st H 232780 32 846 814 ltac:(vm_compute;auto)) as Y.
  split;intro A;unfold tv;rewrite A.
  - pose proof (proj2 (LoadLogic.mux d st H 99489 835 682 32 66481 (node 232805) (node 232780)
      _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit _ _ H 66481 835 245 ltac:(vm_compute;auto)) X Y)) as V.
    unfold word at 1. rewrite (WbBase.observed_pin _ _ _ _ _ V). change ( (if flag st 66481 then word st 232805 else word st 232780) = (if negb (flag st 66481) then word old 235475 else word old 235477) ).
    rewrite M,S. destruct (flag st 66481);reflexivity.
  - pose proof (RobFlags.bit_at d st H (Tap 224307 12 (Some 0) 156 944)
       ltac:(vm_compute;repeat constructor;discriminate)) as B.
    assert (R : row_at cells 160 15 = Some (assignment 224331 32
      (VExprCond (tap_expr 1 (Tap 224307 12 (Some 0) 156 944)) (node 232805) (node 232780))))
      by (vm_compute;reflexivity).
    assert (V : rd d st 224331 = value 32 (if ModeRef.delegate st then word st 232805 else word st 232780)).
    { apply (compute _ _ H _ _ _ _ _ _ R).
      destruct X as [P X]. destruct Y as [Q Y].
      apply resize_same;[lia|destruct (ModeRef.delegate st);assumption|].
      exact (choose d st _ (ModeRef.delegate st) _ _ B X Y). }
    rewrite (proj2 (PhysicalPc.get d st H 224331 32 160 15 ltac:(vm_compute;auto))) in V.
    injection V as V. rewrite V,M,S. destruct (ModeRef.delegate st);reflexivity.
Qed.
End Vector.
