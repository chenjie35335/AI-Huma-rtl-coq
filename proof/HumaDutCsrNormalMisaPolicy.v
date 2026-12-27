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
From Huma Require Import HumaDutCsrNormalMisa HumaDutCsrNormalMisaValue HumaDutCsrNormalMisaLink
  HumaDutCsrNormalReadDut HumaDutCsrNormalPort HumaDutCsrNormalReadResult HumaCsrChecker.
Import Bus.
Local Open Scope Z_scope.
Module CsrNormalMisaPolicy.
Import CsrNormalMisa CsrNormalPort.
Definition width_ok x := Z.testbit x 31 = false /\ Z.testbit x 30 = true.
Definition preserves old :=
  if ctrl old =? 2 then Z.testbit (operand old) 31 = false else
  if ctrl old =? 3 then Z.testbit (operand old) 30 = false else width_ok (operand old).
Definition history (s:nat->IFF) k :=
  forall j, (j<k)%nat ->
  let old := fst (s j) in run old=true -> hit old=true -> preserves old.
Lemma width x : width_ok x -> bitSlice x 30 32 = 1.
Proof.
  intros [A B].
  pose proof (StatusBits.field_bit x 30 2 0 ltac:(lia) ltac:(lia)) as X.
  pose proof (StatusBits.field_bit x 30 2 1 ltac:(lia) ltac:(lia)) as Y.
  change (Z.testbit (bitSlice x 30 32) 0 = Z.testbit x 30) in X.
  change (Z.testbit (bitSlice x 30 32) 1 = Z.testbit x 31) in Y.
  rewrite B in X. rewrite A in Y.
  pose proof (bitSlice_bounds 30 32 x) as D. change (0<=bitSlice x 30 32<4) in D.
  assert (bitSlice x 30 32=0 \/ bitSlice x 30 32=1 \/ bitSlice x 30 32=2 \/ bitSlice x 30 32=3)
    as [Z0|[Z0|[Z0|Z0]]] by lia;rewrite Z0 in X,Y |- *;first [discriminate|reflexivity].
Qed.
Lemma read_misa d old : observed d old -> hit old=true ->
  read_csr old=word old 235483.
Proof.
  intros H Y. apply andb_true_iff in Y as [_ T]. apply Z.eqb_eq in T.
  pose proof (CsrNormalReadDut.bus _ _ H) as X. rewrite T in X.
  cbn [Z.eqb Pos.eqb] in X. rewrite ?Z.lor_0_l,?Z.lor_0_r in X. exact X.
Qed.
Lemma exact old : read_csr old=word old 235483 -> width_ok (word old 235483) ->
  (width_ok (CsrNormalPort.result old) <-> preserves old).
Proof.
  intros R [A B]. unfold CsrNormalPort.result,preserves,width_ok. rewrite R.
  destruct (ctrl old =? 2).
  - rewrite !Z.lor_spec,A,B,orb_false_r,orb_true_r. tauto.
  - destruct (ctrl old =? 3);[|tauto].
    rewrite !Z.land_spec,A,B,andb_false_r,andb_true_r,inv_bit,negb_true_iff by lia. tauto.
Qed.
Lemma immediate old :
  (ctrl old=2 \/ ctrl old=3) -> 0<=operand old<32 -> preserves old.
Proof.
  intros D B.
  assert (Q:operand old mod 2^5 = operand old) by (apply Z.mod_small;exact B).
  unfold preserves. rewrite <- Q. destruct D as [->| ->].
  - change (Z.testbit (operand old mod 2^5) 31=false). apply Z.mod_pow2_bits_high;lia.
  - change (Z.testbit (operand old mod 2^5) 30=false). apply Z.mod_pow2_bits_high;lia.
Qed.
Theorem held start env s k : DutTrace.legal start env s k -> history s k ->
  k<>O -> width_ok (word (fst (s k)) 235483).
Proof.
  induction k as [|j IH];[intros L Q N;contradiction|]. intros L Q _.
  destruct (CsrNormalMisa.edge _ _ _ _ L) as (_ & X & Y). rewrite X.
  destruct (run (fst (s j))) eqn:B;[|split;reflexivity].
  assert (N:j<>O) by (intro T;discriminate (Y T)).
  assert (R:history s j) by (intros m J;apply Q;lia).
  pose proof (DutEdge.previous _ _ _ _ L) as P. specialize (IH P R N). unfold next.
  destruct (hit (fst (s j))) eqn:W;[|exact IH].
  destruct (Frame.at_edge _ _ _ _ P) as [d H].
  rewrite (CsrNormalPort.edge _ _ _ _ P).
  exact (proj2 (exact _ (read_misa _ _ H W) IH) (Q j ltac:(lia) B W)).
Qed.
Theorem reference start env s k :
  DutTrace.legal start env s (S k) -> PhysicalGuard.active (fst (s (S k))) ->
  history s k -> bitSlice (word (fst (s (S k))) 232775) 30 32 = 1.
Proof.
  intros L A Q. rewrite (proj1 (CsrNormalMisa.edge _ _ _ _ L)). apply width.
  apply (held _ _ _ _ (DutEdge.previous _ _ _ _ L) Q). intro T. subst k.
  pose proof (proj1 (proj2 (proj1 (EdgeRetire.active_iff _ _ _ _ L) A))) as R.
  destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & Y & _).
  pose proof (Retire.unique _ _ _ _ _ R Y). discriminate.
Qed.
Theorem compatible start env s k st c :
  DutTrace.legal start env s (S k) -> PhysicalGuard.active (fst (s (S k))) ->
  history s k -> CsrNormalMisaLink.compatible s k st c.
Proof.
  intros L A Q j (B & R & W & T) X.
  assert (P:value_at s k = word (fst (s j)) 323818).
  { clear L A Q. induction k as [|k IH];[lia|].
    cbn [value_at]. destruct (Nat.eq_dec j k) as [->|F].
    - now rewrite R,W.
    - destruct (T k ltac:(lia)) as [U V]. rewrite U,V. apply IH;[lia|].
      intros h J;apply T;lia. }
  pose proof (reference _ _ _ _ L A Q) as M.
  rewrite (CsrNormalMisa.reference _ _ _ _ L A),P,X in M. discriminate.
Qed.
End CsrNormalMisaPolicy.
