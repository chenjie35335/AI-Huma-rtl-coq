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
From Huma Require Import HumaDutCsrNormalAligned HumaDutCsrNormalData.
Module CsrNormalImmediate.
Import CsrNormalAligned.
Definition kind f := In f [1;2;3;5;6;7].
Definition zimm x := bitSlice x 15 20.
Definition command x := bitSlice (LoadHistory.funct3 x) 0 2.
Definition source x st := if 4 <=? LoadHistory.funct3 x then zimm x else CsrNormalData.arg st.
Section Circuit.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation G := (good d st).
Lemma immediate : PhysicalGuard.active st -> LoadDecode.accepted st = true ->
  In (decode st mod 2^32) [20595;24691;28787] ->
  CsrNormalData.imm st = zimm (word st 209152).
Proof.
  intros [A _] Acc C. unfold LoadDecode.accepted in Acc.
  apply andb_true_iff in Acc as [I F]. apply negb_true_iff in I.
  assert (V : G 5 CsrRead.operand (zimm (word st 209152))) by
    exact (good_tap _ _ H 5 (Tap 209152 32 (Some 15) 197%nat 62%nat)
      ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)).
  assert (W : G 5 (node 210210) (word st 210210)) by
    exact (good_tap _ _ H 5 (Tap 210210 5 None 403 365) ltac:(lia) ltac:(vm_compute;auto)).
  pose proof (decode_eq _ _ H 209413 198 113 20595 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209413.
  pose proof (mux _ _ H 210212 406 655 5 209413 CsrRead.operand (node 210210) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209413 V W) as Y210212.
  pose proof (decode_eq _ _ H 209404 198 112 24691 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209404.
  pose proof (mux _ _ H 210219 413 4 5 209404 CsrRead.operand (node 210212) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209404 V Y210212) as Y210219.
  pose proof (decode_eq _ _ H 209402 198 111 28787 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209402.
  pose proof (mux _ _ H 210234 415 857 5 209402 CsrRead.operand (node 210219) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209402 V Y210219) as Y210234.
  pose proof (decode_eq _ _ H 209387 198 110 4111 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209387.
  pose proof (mux _ _ H 210236 417 191 5 209387 CsrRead.operand (node 210234) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209387 V Y210234) as Y210236.
  assert (Z0 : G 5 (RV.lit 5 0) 0) by (split;[lia|reflexivity]).
  assert (R : G 5 (node 210236) (zimm (word st 209152))).
  { revert C Y210236. unfold hit. generalize (decode st mod 2^32). intros v D J.
    destruct D as [<- | [<- | [<- | []]]];exact J. }
  pose proof (tap_bit _ _ H 209125 191 81 ltac:(vm_compute;auto)) as OK.
  pose proof (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)) as IRQ.
  assert (S : PhysicalGuard.read d st 104581 true) by
    exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) A).
  pose proof (mux _ _ H 210243 419 82 5 209125 (node 210236) (RV.lit 5 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) OK R Z0) as T.
  pose proof (mux _ _ H 210257 424 7 5 104581 (node 210243) (RV.lit 5 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S T Z0) as U.
  pose proof (mux _ _ H 210259 427 708 5 208728 (RV.lit 5 0) (node 210257) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) IRQ Z0 U) as J.
  rewrite I,F in J.
  destruct J as [_ X]. change (rd d st 210259 = value 5 (zimm (word st 209152))) in X.
  rewrite (proj1 (typed _ _ H 427 708 210259 5 ltac:(vm_compute;auto))) in X.
  unfold CsrNormalData.imm,word. now rewrite X.
Qed.
End Circuit.
Lemma instruction x : In (LoadHistory.key x) [4211;8307;12403;20595;24691;28787] ->
  LoadHistory.opcode x = 115 /\ kind (LoadHistory.funct3 x).
Proof.
  pose proof (bitSlice_bounds 0 7 x) as A. pose proof (bitSlice_bounds 12 15 x) as B.
  change (0 <= LoadHistory.opcode x < 128) in A. change (0<=LoadHistory.funct3 x<8) in B.
  assert (K:LoadHistory.key x = LoadHistory.funct3 x * 4096 + LoadHistory.opcode x).
  { unfold LoadHistory.key. rewrite <- Z.lxor_lor, <- Z.add_nocarry_lxor by
      (apply Z.bits_inj';intros i I;rewrite Z.land_spec,Z.bits_0;
       destruct (Z.lt_ge_cases i 12);[rewrite Z.shiftl_spec_low by lia;reflexivity|
       rewrite <- (Z.mod_small _ _ A);change 128 with (2^7);rewrite Z.mod_pow2_bits_high by lia;apply andb_false_r]).
    rewrite Z.shiftl_mul_pow2 by lia. reflexivity. }
  rewrite K. unfold kind. cbn [In]. lia.
Qed.
Lemma writes st : BankRef.asserted st = true ->
  In (decode st mod 2^32) [4211;8307;12403;20595;24691;28787].
Proof.
  intro E. destruct (in_dec Z.eq_dec (decode st mod 2^32) [4211;8307;12403;20595;24691;28787])
    as [U|U];[exact U|].
  destruct (CsrCommands.other _ U) as (A & B & C & D & F & G). unfold BankRef.asserted in E.
  rewrite A,B,C,D,F,G in E. discriminate E.
Qed.
Lemma decoded d st x :
  observed d st -> PhysicalGuard.active st -> LoadDecode.accepted st = true ->
  word st 209152 = x -> BankRef.asserted st = true ->
  mode st = command x /\ selected st = source x st.
Proof.
  intros H A E X T.
  pose proof (writes st T) as K. pose proof (LoadHistory.canonical st) as D.
  rewrite X in D. rewrite D in K. destruct (instruction _ K) as [O F].
  assert (I: In (decode st mod 2^32) [20595;24691;28787] -> CsrNormalData.imm st = zimm x).
  { intro P. rewrite <- X. exact (immediate _ _ H A E P). }
  unfold LoadHistory.key in D. rewrite O in D.
  unfold mode,command,selected,source,BankRef.asserted,CsrCommands.writes,modifies,
    writes_i,clears_i,take,hit in T |- *.
  rewrite D in T |- *. destruct F as [F|[F|[F|[F|[F|[F|[]]]]]]];rewrite <- F in D,T |- *.
  all: match type of D with _ = ?rhs => let a := (eval vm_compute in rhs) in change rhs with a in D,T |- * end.
  all: cbn [Z.eqb Pos.eqb andb orb] in T |- *.
  all: rewrite ?andb_false_l,?andb_false_r,?orb_false_r,?orb_false_l in T |- *.
  all: repeat rewrite orb_false_r in T.
  all: try (rewrite T);try (rewrite I by (rewrite D;cbn [In];auto));split;reflexivity.
Qed.
Theorem trace start env snapshots k a :
  DutTrace.legal start env snapshots k ->
  let st := fst (snapshots k) in let i := Slots.slot (env k) in
  PhysicalGuard.active st -> enabled st a = true ->
  mode st = command (LoadFetch.raw st i) /\ selected st = source (LoadFetch.raw st i) st.
Proof.
  intros L st i A E. unfold enabled in E. rewrite !andb_true_iff in E.
  destruct E as [[F _] T]. pose proof (LoadFetch.fetch _ _ _ _ L A) as X.
  fold st i in X. rewrite F in X. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  exact (decoded _ _ _ H A F X T).
Qed.
End CsrNormalImmediate.
