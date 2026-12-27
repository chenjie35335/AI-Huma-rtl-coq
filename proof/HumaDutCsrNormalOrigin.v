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
From Huma Require Import HumaDutCsrNormalSlotHistory HumaDutCsrNormalSlotFields HumaDutCsrNormalIssue
  HumaDutCsrNormalExecute HumaDutCsrNormalHistory HumaDutCsrNormalImmediate HumaDutCsrNormalPort
  HumaDutCsrNormalData HumaDutCsrNormalBuffer HumaDutMatchReplay HumaDutMatchHistory
  HumaDutMatchRead HumaDutMatchWrite HumaDutReadZero HumaDutChecker HumaDutFetchLine.
Module CsrNormalOrigin.
Import CsrNormalIssue CsrNormalSlotHistory.
Definition allocation snapshots j id :=
  let n := Z.to_nat id in
  match nth_error MatchHistory.rows n with
  | Some r => MatchReplay.trace snapshots j n r
  | None => 0
  end.
Definition intact (s:nat->IFF) (h k:nat) tag :=
  forall r, nth_error MatchHistory.rows (Z.to_nat tag) = Some r ->
  forall j, (h<=j<k)%nat ->
    flag (fst (s j)) PhysicalGuard.running = true /\
    flag (fst (s j)) (ReadZero.id (MatchWrite.enable r)) = false.
Lemma keep s h k tag : (h<=k)%nat -> intact s h k tag ->
  allocation s k tag = allocation s h tag.
Proof.
  unfold allocation,intact. destruct (nth_error MatchHistory.rows (Z.to_nat tag)) as [r|];
    [|reflexivity].
  induction k as [|j IH];intros J Q.
  - assert (h=O) by lia. subst;reflexivity.
  - destruct (Nat.eq_dec h (S j)) as [->|N];[reflexivity|].
    rewrite <- (IH ltac:(lia) ltac:(intros x X n U;exact (Q x X n ltac:(lia)))).
    destruct (Q r eq_refl j ltac:(lia)) as [P V].
    destruct j;[reflexivity|]. cbn [MatchReplay.trace]. unfold MatchReplay.at_cycle. now rewrite P,V.
Qed.
Definition decoded src st x :=
  cmd src = LoadHistory.funct3 x /\
  immediate src = (4 <=? LoadHistory.funct3 x) /\
  (if 4 <=? LoadHistory.funct3 x then imm src = CsrNormalImmediate.zimm x
    else operand src = CsrNormalData.arg st).
Definition correspondence s k old st i :=
  let src := source s k in let h := cycle s k in
  rob src = MatchRead.robid old i /\
  ((intact s h k (rob src) /\ decoded src st (allocation s h (rob src))) \/
    decoded src st (allocation s k (rob src))).
Lemma transfer src ex st x :
  origin src ex -> decoded src st x -> CsrNormalExecute.issued ex st x.
Proof.
  intros (A & B & C & D & _) (F & G & V).
  unfold CsrNormalExecute.issued,CsrNormalBuffer.func,flag.
  rewrite A,B,C,D. exact (conj F (conj G V)).
Qed.
Section Trace.
Variables start:State.
Variables env:nat -> State.
Variables s:nat -> IFF.
Variable k:nat.
Hypothesis L:DutTrace.legal start env s (S k).
Let old := fst (s k).
Let st := fst (s (S k)).
Let i := Slots.slot (env (S k)).
Hypothesis A:PhysicalGuard.active st.
Hypothesis C:CsrIrq.arbitration old st.
Hypothesis M:CsrIrq.taken old = false -> PhysicalChecker.matching old st i.
Lemma retired a : enabled st a = true ->
  LoadFetch.raw st i = allocation s k (MatchRead.robid old i).
Proof.
  unfold enabled. rewrite !andb_true_iff. intros [[E _] _].
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  assert (T:CsrIrq.taken old = false).
  { rewrite (proj1 C),<-(Interrupt.selected d st H A).
    unfold LoadDecode.accepted in E. apply andb_true_iff in E as [Y _]. now apply negb_true_iff. }
  pose proof (M T (or_intror E)) as F. pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
  unfold st,i. rewrite (FetchLine.previous _ _ _ _ _ L I). fold old i. rewrite <- F.
  change (allocation s k (MatchRead.robid old i)) with (MatchReplay.dispatched s k i).
  destruct k as [|j].
  - pose proof (proj1 (proj2 (proj1 (EdgeRetire.active_iff _ _ _ _ L) A))) as R.
    destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & Y & _).
    pose proof (Retire.unique _ _ _ _ _ R Y). discriminate.
  - exact (MatchReplay.exact_word _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I).
Qed.
Theorem issued a :
  CsrReadonly.write old a = true -> enabled st a = true ->
  correspondence s k old st i ->
  CsrNormalExecute.issued (CsrNormalHistory.packet s k) st (LoadFetch.raw st i).
Proof.
  intros W E [Tag D].
  destruct (CsrNormalSlotHistory.trace _ _ _ _ _ L A W) as (T & _ & _ & O).
  apply (transfer _ _ _ _ O). rewrite (retired _ E),<- Tag.
  destruct D as [[B Y]|D];[|exact D]. rewrite (keep s (cycle s k) k _ ltac:(lia) B). exact Y.
Qed.
End Trace.
End CsrNormalOrigin.
