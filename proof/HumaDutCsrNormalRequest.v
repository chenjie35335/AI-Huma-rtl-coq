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
From Huma Require Import HumaDutCsrNormalBuffer HumaDutCsrNormalHistory HumaDutCsrNormalImmediate
  HumaDutCsrNormalPort HumaDutCsrNormalExecute.
Module CsrNormalRequest.
Import CsrNormalBuffer CsrNormalHistory CsrNormalImmediate.
Definition permits f z := (f =? 1) || (f =? 5) || negb (z =? 0).
Section Circuit.
Variables d ex:State.
Hypothesis H:observed d ex.
Local Notation B := (PhysicalGuard.read d ex).
Lemma compare k n a :
  row_at cells 7 n = Some (eqn k (test (node 236685) (RV.lit 3 a))) ->
  0 <= a < 2^3 -> B k (func ex =? a).
Proof.
  intros T A. apply (compute _ _ H _ _ _ _ _ _ T).
  destruct (typed _ _ H 849 713 236685 3 ltac:(vm_compute;auto)) as [R [x [W X]]].
  unfold func,word. rewrite X. unfold ev,test,node,RV.resize,RV.cast.
  cbn [evalExpr sfbits]. unfold rd in R. rewrite R,X.
  change (ev d ex (RV.resize 1 (RV.lit 1 (Z.b2z ((x mod 2^3) =? (a mod 2^3))))) =
    value 1 (Z.b2z (x =? a))).
  rewrite (Z.mod_small _ _ W),(Z.mod_small _ _ A). destruct (x =? a);reflexivity.
Qed.
Lemma nonzero : B 53418 (negb (word ex 236687 =? 0)).
Proof.
  assert (Z0:B 53415 (word ex 236687 =? 0)).
  { apply (compute _ _ H 53415 1 7 599 (VExprUniOp VUniNot (node 236687)) _
      ltac:(vm_compute;reflexivity)).
    destruct (PhysicalPc.get _ _ H 236687 32 849 715 ltac:(vm_compute;auto)) as [R X].
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in X. rewrite X.
    change (ev d ex (RV.resize 1 (RV.lit 1 (Z.b2z (word ex 236687 mod 2^32 =? 0)))) =
      value 1 (Z.b2z (word ex 236687 =? 0))).
    rewrite (Z.mod_small _ _ R). destruct (word ex 236687 =? 0);reflexivity. }
  apply (compute _ _ H 53418 1 26 34 (VExprUniOp VUniNot (node 53415)) _
      ltac:(vm_compute;reflexivity)).
  unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in Z0.
  rewrite Z0. destruct (word ex 236687 =? 0);reflexivity.
Qed.
Lemma enable : issue ex = flag ex 52768 && permits (func ex) (word ex 236687).
Proof.
  pose proof (CsrIrq.lor _ _ H 53414 26 33 53412 53413 _ _ ltac:(vm_compute;reflexivity)
    (compare 53412 597 1 ltac:(vm_compute;reflexivity) ltac:(lia))
    (compare 53413 598 5 ltac:(vm_compute;reflexivity) ltac:(lia))) as C.
  pose proof (CsrIrq.lor _ _ H 53419 93 132 53414 53418 _ _ ltac:(vm_compute;reflexivity) C nonzero) as G.
  exact (ReadRoute.bit_value _ _ _ _ (CsrIrq.land _ _ H 53420 296 936 52768 53419 _ _
    ltac:(vm_compute;reflexivity) (tap_bit _ _ H 52768 296 94 ltac:(vm_compute;auto)) G)).
Qed.
Lemma index : issue ex = true -> idx ex = word ex 236238.
Proof.
  rewrite enable. intros E. apply andb_true_iff in E as [T _].
  assert (Z0:good d ex 12 (RV.lit 12 0) 0) by (split;[lia|reflexivity]).
  pose proof (tap_bit _ _ H 52768 296 94 ltac:(vm_compute;auto)) as V. rewrite T in V.
  destruct (mux d ex H 53425 296 938 12 52768 (node 236238) (RV.lit 12 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) V (PhysicalPc.get _ _ H 236238 12 849 266 ltac:(vm_compute;auto)) Z0) as [_ P].
  change (rd d ex 53425 = value 12 (word ex 236238)) in P.
  rewrite (proj1 (typed _ _ H 296 938 53425 12 ltac:(vm_compute;auto))) in P.
  unfold idx,word. now rewrite P.
Qed.
End Circuit.
Theorem trace start env snapshots k a :
  DutTrace.legal start env snapshots (S k) ->
  let old := fst (snapshots k) in let st := fst (snapshots (S k)) in
  let ex := packet snapshots k in
  PhysicalGuard.active st -> CsrReadonly.write old a = true ->
  (last snapshots k < k)%nat /\ flag ex 52768 = true /\ word ex 236238 = a /\
  permits (func ex) (word ex 236687) = true /\
  CsrNormalPort.ctrl old = op ex /\ CsrNormalPort.operand old = src ex.
Proof.
  intros L old st ex A W.
  destruct (CsrNormalHistory.trace _ _ _ _ _ L A W) as (J & I & Y & M & R).
  assert (K:DutTrace.legal start env snapshots (last snapshots k)).
  { destruct L as (m & ins & outs & rows & G & U & O & B & T & V & Q).
    exists m,ins,outs,rows. refine (conj G (conj U (conj O (conj B (conj T (conj V _)))))).
    intros j E;apply Q;lia. }
  destruct (Frame.at_edge _ _ _ _ K) as [d H].
  fold ex in I,Y. rewrite (index d ex H I) in Y. rewrite (enable d ex H) in I. apply andb_true_iff in I as [B C].
  exact (conj J (conj B (conj Y (conj C (conj M R))))).
Qed.
Lemma immediate ex st x d :
  observed d ex -> CsrNormalExecute.issued ex st x ->
  In (LoadHistory.funct3 x) [5;6;7] ->
  issue ex = (flag ex 52768 && ((LoadHistory.funct3 x =? 5) || negb (zimm x =? 0))) /\
  op ex = command x /\ src ex = zimm x.
Proof.
  intros H [F [S V]] T. rewrite (enable _ _ H).
  unfold permits,op,command,src. rewrite F,S.
  destruct T as [T|[T|[T|[]]]];rewrite <-T in V |- *;change (word ex 236687 = zimm x) in V;rewrite V;repeat split.
Qed.
End CsrNormalRequest.
