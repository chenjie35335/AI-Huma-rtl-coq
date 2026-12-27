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
From Huma Require Import HumaDutCsrNormalBuffer HumaDutCsrNormalPort HumaDutCsrNormalHistory
  HumaDutCsrNormalRequest HumaDutInput HumaDutCsrNormalSlotMux HumaDutCsrNormalSlotFields
  HumaDutCsrNormalSlotGate.
Module CsrNormalSlotHistory.
Import CsrNormalSlotMux CsrNormalSlotFields CsrNormalSlotGate.
Definition origin src ex :=
  word ex 236685 = incoming src 114 3 /\
  word ex 236698 = incoming src 118 1 /\
  word ex 236687 = incoming src 75 32 /\
  word ex 236697 = word src 333944 /\
  word ex 236694 = incoming src 19 7 /\
  word ex 236693 = incoming src 5 1 /\
  word ex 236238 = incoming src 26 12.
Fixpoint last_load (s:nat->IFF) (k:nat) : nat :=
  match k with
  | O => O
  | S j => if load (fst (s j)) then j else last_load s j
  end.
Definition cycle s k := last_load s (CsrNormalHistory.last s k).
Definition source (s:nat->IFF) k := fst (s (cycle s k)).
Lemma step start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots j) in let ex := fst (snapshots (S j)) in
  exists d a b, observed d st /\ observed a st /\ DutEdge.updates a st ex /\
    PhysicalGuard.read d st 2 b /\ (b=true -> j<>O).
Proof.
  intros L st ex.
  pose proof (DutEdge.previous _ _ _ _ L) as P.
  destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  destruct (DutInput.at_edge _ _ _ _ P) as [d' [H' [A D]]].
  destruct (D _ _ _ Retire.reset_row) as [z [B Z0]].
  change (0<=z<2) in B. change (sfind 2 (env j) = value 1 z) in Z0.
  assert (T : exists b, z=Z.b2z b).
  { assert (z=0 \/ z=1) as [-> | ->] by lia; [exists false|exists true];reflexivity. }
  destruct T as [b ->].
  assert (R : PhysicalGuard.read d' (fst (snapshots j)) 2 b)
    by exact (eq_trans (A _ _ _ Retire.reset_row) Z0).

  exists d',d,b. refine (conj H' (conj H (conj U (conj R _)))).
  intros E N. subst b j.
  destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & [_ X] & _).
  change (sfind 2 (env O) = value 1 0) in X. rewrite X in Z0. discriminate Z0.
Qed.
Lemma past start env snapshots k :
  DutTrace.legal start env snapshots k -> k<>O ->
  let ex := fst (snapshots k) in let src := fst (snapshots (last_load snapshots k)) in
  occupied ex = true -> (last_load snapshots k < k)%nat /\ load src = true /\ origin src ex.
Proof.
  induction k as [|j IH];[intros L X;contradiction|].
  intros L _ ex src V.
  destruct (step _ _ _ _ L) as (d & a & b & H & J & U & R & N).
  destruct (next d _ H a ex b J U R V) as (E & O & X & Y).
  unfold src. cbn [last_load]. unfold lines in X.
  destruct (load (fst (snapshots j))) eqn:W.
  - split;[lia|]. split;[exact W|]. unfold origin. tauto.
  - destruct O as [O|O];[discriminate O|].
    destruct (IH (DutEdge.previous _ _ _ _ L) (N E) O) as (P & Q & T).
    destruct X as (A & B & C & D & F & G).
    split;[lia|]. split;[exact Q|]. unfold origin. now rewrite A,B,C,D,F,G,Y.
Qed.
Lemma nonzero start env snapshots k :
  DutTrace.legal start env snapshots k -> k<>O ->
  CsrNormalBuffer.valid (fst (snapshots k)) = true -> CsrNormalHistory.last snapshots k <> O.
Proof.
  induction k as [|j IH];[intros L X;contradiction|].
  intros L _ V. destruct (step _ _ _ _ L) as (d & a & b & H & J & U & R & N).
  destruct (CsrNormalBuffer.path d _ H a _ b J U R V) as [E X].
  cbn [CsrNormalHistory.last]. destruct (CsrNormalBuffer.issue (fst (snapshots j)));
    [exact (N E)|exact (IH (DutEdge.previous _ _ _ _ L) (N E) (proj1 X))].
Qed.
Theorem trace start env snapshots k a :
  DutTrace.legal start env snapshots (S k) ->
  let old := fst (snapshots k) in let st := fst (snapshots (S k)) in
  let ex := CsrNormalHistory.packet snapshots k in let src := source snapshots k in
  PhysicalGuard.active st -> CsrReadonly.write old a = true ->
  (cycle snapshots k < CsrNormalHistory.last snapshots k < k)%nat /\
  load src = true /\ incoming src 26 12 = a /\ origin src ex.
Proof.
  intros L old st ex src A W.
  destruct (CsrNormalRequest.trace _ _ _ _ _ L A W) as (J & F & X & _).
  destruct (DutEdge.at_edge _ _ _ _ L) as [d [H _]].
  unfold CsrReadonly.write in W. rewrite (BankRead.grant_value d old H) in W.
  rewrite !andb_true_iff in W. destruct W as [[_ V] _].
  assert (K:DutTrace.legal start env snapshots (CsrNormalHistory.last snapshots k)).
  { destruct L as (m & ins & outs & rows & G & U & O & B & T & Z0 & Q).
    exists m,ins,outs,rows. refine (conj G (conj U (conj O (conj B (conj T (conj Z0 _)))))).
    intros j E;apply Q;lia. }
  destruct (Frame.at_edge _ _ _ _ K) as [p T].
  pose proof (nonzero _ _ _ _ (DutEdge.previous _ _ _ _ L) ltac:(lia) V) as N.
  destruct (past _ _ _ _ K N (live _ _ T F)) as (Y & D & B).
  refine (conj (conj Y J) (conj D (conj _ B))).
  destruct B as (_ & _ & _ & _ & _ & _ & E). exact (eq_trans (eq_sym E) X).
Qed.
End CsrNormalSlotHistory.
