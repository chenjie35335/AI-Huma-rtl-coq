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
From Huma Require Import HumaDutCsrNormalOrigin HumaDutCsrNormalIssue HumaDutCsrNormalExecute
  HumaDutCsrNormalImmediate HumaDutCsrNormalPort HumaDutCsrNormalData HumaDutCsrNormalEpc
  HumaDutCsrNormalHistory HumaDutCsrNormalPins HumaDutCsrNormalRef HumaDutCsrNormalFinal
  HumaDutCsrNormalBank HumaDutChecker.
From Huma Require Import HumaDutCsrNormalLink HumaDutCsrNormalAligned HumaDutCsrNormalBitMatch
  HumaDutCsrNormalWrite HumaDutCsrNormalBuffer.
From Huma Require Import HumaDutCsrNormalMasked HumaDutCsrNormalReadBits
  HumaDutCsrNormalReadResult HumaDutCsrNormalRead.
From Huma Require Import HumaDutCsrNormalMisa HumaDutCsrNormalMisaValue HumaDutCsrNormalReadLink.
Module CsrNormalMisaLink.
Import CsrNormalMisa CsrNormalMisaValue.
(* The only bad width comes from a prior committed write since reset.
   Its zero read value is harmless if no retained bit changes. *)
Definition masked_zero st c :=
  forall i, CsrNormalBitMatch.low (addr c)<=i<32 ->
  CsrNormalReadBits.observed_bit st i=true -> Z.testbit (word st (pre (cs c))) i=false.
Definition compatible s k st c :=
  forall j, latest s k j -> bitSlice (word (fst (s j)) 323818) 30 32 = 2 -> masked_zero st c.
Lemma stable_ok start env s k st c : DutTrace.legal start env s k ->
  stable s k -> compatible s k st c.
Proof.
  intros L Q j (B & R & W & T) X. rewrite (Q j B R W) in X.
  assert (K:DutTrace.legal start env s j).
  { destruct L as (m & ins & outs & rows & G & U & O & Z0 & E & Z1 & P).
    exists m,ins,outs,rows. refine (conj G (conj U (conj O (conj Z0 (conj E (conj Z1 _)))))).
    intros h J;apply P;lia. }
  assert (N:j<>O).
  { intro E. subst j. destruct k as [|k];[lia|].
    assert (P:DutTrace.legal start env s 1%nat).
    { destruct L as (m & ins & outs & rows & G & U & O & Z0 & E & Z1 & P).
      exists m,ins,outs,rows. refine (conj G (conj U (conj O (conj Z0 (conj E (conj Z1 _)))))).
      intros h J;apply P;lia. }
    rewrite (proj2 (proj2 (edge _ _ _ _ P)) eq_refl) in R. discriminate. }
  assert (S:stable s j) by (intros h J;apply Q;lia).
  rewrite (fixed _ _ _ _ K S N) in X. discriminate X.
Qed.
Definition agree s k old st i c :=
  let prior := CsrNormalReadLink.agree s k old st i c in
  if terminal st i && CsrReadonly.write old (addr c) && enabled st (addr c)
  then (CsrNormalOrigin.correspondence s k old st i /\
        (CsrNormalAligned.mode st <> 1 -> compatible s k st c) /\
        CsrNormalReadBits.fits st c) \/ prior else prior.
Definition requirement s k pins old st i n f :=
  match CsrNormalPins.lookup n, LdEnable.trap old with
  | Some c, false => (possible st i \/ drives_csr old st i = true) -> agree s k old st i c
  | _, _ => CsrNormalFinal.requirement pins old st i n f
  end.
Definition bank s k old st i n c :=
  if CsrNormalBank.shared n then agree s k old st i c else BankStep.agree old st i c.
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
Lemma transfer c :
  CsrNormalRead.shared c -> agree s k old st i c -> CsrNormalReadLink.agree s k old st i c.
Proof.
  intro S. unfold agree.
  destruct (terminal st i && CsrReadonly.write old (addr c) && enabled st (addr c)) eqn:P;
    [|exact (fun X=>X)].
  intros [[G [R T]]|D];[|exact D].
  unfold CsrNormalReadLink.agree. rewrite P.
  destruct (Z.eq_dec (CsrNormalAligned.mode st) 1) as [Y|Y].
  { left. refine (conj G (conj _ T)). contradiction. }
  destruct (Z.eq_dec (bitSlice (word st 232775) 30 32) 2) as [B|B].
  2: { left. exact (conj G (conj (fun _ => B) T)). }
  right. unfold CsrNormalMasked.agree. rewrite P. left. split;[exact G|].
  rewrite !andb_true_iff in P. destruct P as [[_ W] E].
  destruct (DutEdge.at_edge _ _ _ _ L) as [a [H U]].
  pose proof (CsrNormalRead.dut a old st H U c S W) as Q.
  destruct (Frame.at_edge _ _ _ _ L) as [d J].
  pose proof (inactive d st J B) as Z0.
  unfold CsrNormalBitMatch.consistent,CsrNormalBitMatch.low_bits,CsrNormalBitMatch.read_bits.
  rewrite <-Q,Z0. destruct T as (F & I & _). split;[exact (conj F I)|].
  pose proof (reference _ _ _ _ L A) as V. fold st in V. rewrite V in B.
  destruct (origin s k) as [X|(j & D & X)];rewrite X in B;[discriminate B|].
  intros h K O. rewrite Z.bits_0. exact (R Y j D B h K O).
Qed.
Theorem reduce n f : registered n = Some f ->
  requirement s k (env k) old st i n f -> transition st i f.
Proof.
  intros R U. apply (CsrNormalReadLink.reduce _ _ _ _ L A C M n f R).
  unfold CsrNormalReadLink.requirement,requirement in *. fold old st i.
  destruct (CsrNormalPins.lookup n) as [c|] eqn:B,(LdEnable.trap old);try exact U.
  intro X. exact (transfer c (CsrNormalRead.normal n c B) (U X)).
Qed.
Theorem bank_reduce n c : BankPins.lookup n = Some c ->
  bank s k old st i n c -> BankStep.agree old st i c.
Proof.
  intros B U. apply (CsrNormalReadLink.bank_reduce _ _ _ _ L A C M n c B).
  unfold bank,CsrNormalReadLink.bank in *. destruct (CsrNormalBank.shared n) eqn:D;[|exact U].
  exact (transfer c (CsrNormalRead.bank n c D B) U).
Qed.
End Trace.
End CsrNormalMisaLink.
