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
From Huma Require Import HumaDutCsrNormalSkip.
Module CsrPathSkip.
Import CsrNormalSkip.
Definition cert t :=
  row_at cells (r t) (w t) = Some (eqn (g t) (test (RV.lit 12 (a t)) (node 216475))) /\
  row_at cells (p t) (u t) = Some (assignment (x t) 32
    (VExprCond (node (g t)) (RV.lit 32 0) (node (y t)))) /\
  row_at cells (q t) (v t) = Some (assignment (m t) 32
    (VExprCond (node (g t)) (RV.lit 32 (mask t)) (node (n t)))) /\
  (0<=?a t) && (a t<?4096) && ((a t<?832) || (836<?a t)) &&
    (0<=? mask t) && (mask t <? 2^32) = true.
Definition through k b h c :=
  forall d st z l, observed d st -> 832<=word st 216475<=836 ->
  good d st 32 (node h) z -> good d st 32 (node c) l ->
  good d st 32 (node k) z /\ good d st 32 (node b) l.
Lemma skip t : cert t -> through (x t) (m t) (y t) (n t).
Proof.
  intros (T0 & T1 & T2 & B) d st z l H V Y N.
  rewrite !andb_true_iff,orb_true_iff,!Z.leb_le,!Z.ltb_lt in B.
  pose proof (select _ _ _ _ _ _ H T0 ltac:(lia)) as F.
  rewrite (proj2 (Z.eqb_neq (a t) (word st 216475)) ltac:(lia)) in F.
  assert (Z0:good d st 32 (RV.lit 32 0) 0) by (split;[lia|reflexivity]).
  assert (M:good d st 32 (RV.lit 32 (mask t)) (mask t)) by (split;[lia|reflexivity]).
  split;[exact (mux _ _ H _ _ _ _ _ _ _ _ _ _ T1 ltac:(lia) F Z0 Y)|
    exact (mux _ _ H _ _ _ _ _ _ _ _ _ _ T2 ltac:(lia) F M N)].
Qed.
Fixpoint sequence k b h c ts :=
  match ts with
  | [] => k=h /\ b=c
  | t::tail => k=x t /\ b=m t /\ cert t /\ sequence (y t) (n t) h c tail
  end.
Lemma chain k b h c ts : sequence k b h c ts -> through k b h c.
Proof.
  revert k b. induction ts as [|t ts IH];intros k b;cbn [sequence].
  - intros [-> ->] d st z l H V Y N. exact (conj Y N).
  - intros (-> & -> & T & L) d st z l H V Y N.
    destruct (IH _ _ L d st z l H V Y N) as [P Q]. exact (skip t T d st z l H V P Q).
Qed.
End CsrPathSkip.

From Huma Require Import HumaDutResult HumaDutResultCheck.
Module CsrSkipCheck.
Import CsrNormalSkip.
Lemma narrow k b h c : CsrPathSkip.through k b h c -> through k b h c.
Proof. intros F d st z l H V. apply (F d st z l H). lia. Qed.

Definition stage_ok f t :=
  ResultCheck.drives_b f (Result.P (g t) (r t) (w t)) 1 (test (RV.lit 12 (a t)) (node 216475)) &&
  ResultCheck.drives_b f (Result.P (x t) (p t) (u t)) 32
    (VExprCond (node (g t)) (RV.lit 32 0) (node (y t))) &&
  ResultCheck.drives_b f (Result.P (m t) (q t) (v t)) 32
    (VExprCond (node (g t)) (RV.lit 32 (mask t)) (node (n t))) &&
  ((0<=?a t) && (a t<?4096) && ((a t<?832) || (836<?a t)) &&
    (0<=? mask t) && (mask t <? 2^32)).
Lemma stage_sound ps t : stage_ok (ResultCheck.cache ps) t=true -> CsrPathSkip.cert t.
Proof.
  unfold stage_ok. rewrite !andb_true_iff. intros [[[A B] C] D].
  split;[exact (ResultCheck.drives_ok _ _ _ _ A)|].
  split;[exact (ResultCheck.drives_ok _ _ _ _ B)|].
  split;[exact (ResultCheck.drives_ok _ _ _ _ C)|]. now rewrite !andb_true_iff.
Qed.
Fixpoint check f k b h c ts :=
  match ts with
  | [] => (k=?h) && (b=?c)
  | t::tail => (k=?x t) && (b=?m t) && stage_ok f t && check f (y t) (n t) h c tail
  end.
Lemma sound ps k b h c ts : check (ResultCheck.cache ps) k b h c ts=true ->
    CsrPathSkip.through k b h c.
Proof.
  enough (check (ResultCheck.cache ps) k b h c ts=true -> CsrPathSkip.sequence k b h c ts) by (intro E;apply (CsrPathSkip.chain _ _ _ _ ts);auto).
  revert k b. induction ts as [|t ts IH]; intros k b;cbn [check CsrPathSkip.sequence].
  - now rewrite andb_true_iff,!Z.eqb_eq.
  - rewrite !andb_true_iff,!Z.eqb_eq. intros [[[A B] C] D].
    exact (conj A (conj B (conj (stage_sound _ _ C) (IH _ _ D)))).
Qed.
End CsrSkipCheck.
