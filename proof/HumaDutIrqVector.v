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
From Huma Require Import HumaDutVector HumaDutTvec HumaDutIrqTarget.
Module IrqVector.
Definition code st := if flag st 57020 then word st 57075 else word st 57096.
Definition base_expr a p n := join 32 2 (tap_expr 30 (Tap a 32 (Some 2) p n)) (RV.lit 2 0).
Definition delta c := join 32 6 (RV.lit 26 0) (join 6 2 (node c) (RV.lit 2 0)).
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma offset_value c p n : located p n c 4 -> good d st 32 (delta c) (word st c*4).
Proof.
  intro A. destruct (PhysicalPc.get _ _ H _ _ _ _ A) as [B C].
  pose proof (join_value d st 4 2 (node c) (RV.lit 2 0) _ 0 ltac:(lia) ltac:(lia) C eq_refl) as V.
  rewrite (Tvec.shift _ _ B) in V.
  pose proof (join_value d st 26 6 (RV.lit 26 0) _ 0 _ ltac:(lia) ltac:(lia) eq_refl V) as F.
  rewrite (Tvec.extend (word st c*4) ltac:(lia)) in F. split;[lia|exact F].
Qed.
Lemma aligned a p n : located p n a 32 ->
  good d st 32 (base_expr a p n) (PhysicalPc.base (word st a)).
Proof.
  intro A.
  assert (P : proper 30 (Tap a 32 (Some 2) p n)) by (split;[exact A|cbn [offset size];repeat split;lia]).
  pose proof (proj2 (good_tap d st H 30 _ ltac:(lia) P)) as X.
  pose proof (join_value d st 30 2 _ (RV.lit 2 0) _ 0 ltac:(lia) ltac:(lia) X eq_refl) as G.
  pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ A)) as B.
  change (0 <= word st a < 4294967296) in B. assert (W : 0<=word st a/4<1073741824) by (split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]). change (0<=word st a/4<2^30) in W.
  change (pick st 30 (Tap a 32 (Some 2) p n)) with (bitSlice (word st a) 2 32) in G.
  rewrite bitSlice_alt in G by lia. unfold bitSlice' in G.
  change (2^2) with 4 in G. change (32-2) with 30 in G.
  rewrite (Z.mod_small _ _ W),(Tvec.shift _ _ W) in G.
  split;[unfold PhysicalPc.base; change (2^32) with 4294967296;change (0<=word st a/4<1073741824) in W;lia|exact G].
Qed.
Lemma lane k p n a b pa na pb nb g pg ng t pt nt c pc nc :
  row_at cells p n = Some (assignment k 32 (VExprCond (node g) (node t) (node a))) ->
  row_at cells pg ng = Some (eqn g (VExprBinOp VBinLAnd (tap_expr 1 (Tap a 32 (Some 0) pa na)) (node b))) ->
  row_at cells pt nt = Some (assignment t 32 (VExprBinOp VBinAdd (base_expr a pa na) (delta c))) ->
  located pa na a 32 -> located pb nb b 1 -> located pt nt t 32 -> located pc nc c 4 ->
  word st a mod 4 = 1 -> flag st b = true ->
  word st k = Tvec.address (word st a) (word st c).
Proof.
  intros R Q W A B T C M F.
  assert (P : proper 1 (Tap a 32 (Some 0) pa na)).
  { unfold proper. cbn [key size offset page index]. repeat split;try assumption;try lia. }
  pose proof (RobFlags.bit_at _ _ H _ P) as X.
  assert (L : bitSlice (word st a) 0 1 = 1).
  { rewrite bitSlice_alt by lia. unfold bitSlice'. change (word st a / 1 mod 2 = 1).
    rewrite Z.div_1_r, <- (Z.mod_mod_divide _ 4 2) by (exists 2;reflexivity).
    rewrite M. reflexivity. }
  change (pick st 1 (Tap a 32 (Some 0) pa na)) with (bitSlice (word st a) 0 1) in X. rewrite L in X.
  pose proof (tap_bit _ _ H _ _ _ B) as Y. rewrite F in Y.
  assert (G : PhysicalGuard.read d st g true).
  { apply (compute _ _ H _ _ _ _ _ _ Q). unfold ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits].
    unfold PhysicalGuard.read in Y. rewrite X. unfold node. cbn [evalExpr]. rewrite Y. reflexivity. }
  pose proof (proj2 (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ R ltac:(lia) G
    (PhysicalPc.get _ _ H _ _ _ _ T) (PhysicalPc.get _ _ H _ _ _ _ A))) as U.
  assert (J : word st k = word st t) by (unfold word at 1;now rewrite (WbBase.observed_pin _ _ _ _ _ U)).
  rewrite J. unfold Tvec.address. rewrite M.
  exact (Tvec.sum _ _ H _ _ _ _ _ _ _ W (aligned _ _ _ A) (offset_value _ _ _ C)).
Qed.
Theorem target : CsrIrq.taken st = true -> Vector.tv st mod 4 = 1 ->
  Redirect.vector st = Tvec.address (Vector.tv st) (code st).
Proof.
  intro T. pose proof (IrqTarget.pending d st H T) as P.
  unfold Redirect.vector,Vector.tv,code. destruct (flag st 57020);intro A.
  - exact (lane 57108 359 97 235475 57007 848 834 104 633 57107 108 89 57106 358 139 57075 357 310
      ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto)
      ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A P).
  - exact (lane 57112 358 137 235477 57008 848 836 108 88 57111 114 776 57110 357 308 57096 356 167
      ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto)
      ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A P).
Qed.
End Circuit.
End IrqVector.
