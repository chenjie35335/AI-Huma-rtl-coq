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
From Huma Require Import HumaDutVector.
Module Tvec.
Definition lo := Tap 224331 32 (Some 0) 160 15.
Definition hi := Tap 224331 32 (Some 2) 160 15.
Definition action := join 6 2 (node 208710) (RV.lit 2 0).
Definition offset32 := join 32 6 (RV.lit 26 0) (node 224358).
Definition aligned := join 32 2 (tap_expr 30 hi) (RV.lit 2 0).
Definition address x c := (PhysicalPc.base x + (if x mod 4 =? 1 then c*4 else 0)) mod 2^32.
Lemma shift x n : 0<=x<2^n -> parts x 0 n 2 = x*4.
Proof.
  intro X. unfold parts. rewrite (Z.mod_small _ _ X),Z.shiftl_mul_pow2 by lia.
  change (Z.lor (x*4) 0 = x*4). apply Z.lor_0_r.
Qed.
Lemma extend x : 0<=x<64 -> parts 0 x 26 6 = x.
Proof.
  intro X. change (Z.lor 0 (x mod 64) = x). rewrite Z.lor_0_l. now apply Z.mod_small.
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H : observed d st.
Lemma select : PhysicalGuard.read d st 224350 (word st 224331 mod 4 =? 1).
Proof.
  pose proof (proj2 (good_tap d st H 2 lo ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate))) as X.
  apply (compute _ _ H 224350 1 161 54 (test (tap_expr 2 lo) (RV.lit 2 1)) _ ltac:(vm_compute;reflexivity)).
  unfold test,ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in X. rewrite X.
  change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (bitSlice (word st 224331) 0 2 mod 4 =? 1)))) =
          value 1 (Z.b2z (word st 224331 mod 4 =? 1))).
  rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.pow_0_r,Z.div_1_r,Z.sub_0_r.
  change (2^2) with 4. rewrite Z.mod_mod by lia. destruct (_ =? _);reflexivity.
Qed.
Lemma delta : good d st 32 offset32 (if word st 224331 mod 4 =? 1 then word st 208710*4 else 0).
Proof.
  destruct (PhysicalPc.get _ _ H 208710 4 134 46 ltac:(vm_compute;auto)) as [B C].
  pose proof (join_value d st 4 2 (node 208710) (RV.lit 2 0) _ 0 ltac:(lia) ltac:(lia) C eq_refl) as V.
  rewrite (shift _ _ B) in V.
  assert (A : good d st 6 action (word st 208710*4)) by (split;[lia|exact V]).
  assert (Z0 : good d st 6 (RV.lit 6 0) 0) by (split;[lia|reflexivity]).
  destruct (LoadLogic.mux d st H 224358 162 54 6 224350 action (RV.lit 6 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) select A Z0) as [P Q].
  pose proof (join_value d st 26 6 (RV.lit 26 0) _ 0 _ ltac:(lia) ltac:(lia) eq_refl Q) as F.
  rewrite (extend _ P) in F. split;[lia|exact F].
Qed.
Lemma align x : PhysicalPc.holds d st 224331 32 x -> ev d st aligned = value 32 (PhysicalPc.base x) /\ 0 <= PhysicalPc.base x < 2^32.
Proof.
  intros [X R].
  change (0 <= x < 4294967296) in X.
  pose proof (Z.div_mod x 4 ltac:(lia)). pose proof (Z.mod_pos_bound x 4 ltac:(lia)).
  assert (B : 0 <= x/4 < 1073741824) by lia.
  assert (A : 0 <= PhysicalPc.base x < 4294967296) by (unfold PhysicalPc.base;lia).
  change (0 <= x < 2^32) in X. change (0 <= x/4 < 2^30) in B. change (0 <= PhysicalPc.base x < 2^32) in A.
  split;[|assumption].
  unfold ev,aligned,hi,tap_expr,join,node,RV.cast,RV.num. cbn [evalExpr key offset]. unfold rd in R. rewrite R.
  change (value 32 (Z.lor ((Z.shiftl (((bitSlice (x mod 2^32) 2 32) mod 2^30) mod 2^32) 2) mod 2^32 mod 2^32) 0)
    = value 32 (PhysicalPc.base x)).
  rewrite Z.mod_mod by lia. rewrite Z.lor_0_r, (Z.mod_small _ _ X), bitSlice_alt by lia. unfold bitSlice'.
  change (value 32 (Z.shiftl ((((x/4) mod 2^30) mod 2^30) mod 2^32) 2 mod 2^32) = value 32 (PhysicalPc.base x)).
  rewrite !Z.mod_mod, (Z.mod_small _ _ B), (Z.mod_small (x/4) (2^32) ltac:(lia)), Z.shiftl_mul_pow2 by lia.
  change (0 <= x/4*2^2 < 2^32) in A. now rewrite (Z.mod_small _ _ A).
Qed.
Lemma sum k p n a b x y :
  row_at cells p n = Some (assignment k 32 (VExprBinOp VBinAdd a b)) ->
  good d st 32 a x -> good d st 32 b y -> word st k = (x+y) mod 2^32.
Proof.
  intros A [X E] [Y F].
  assert (R : rd d st k = value 32 ((x+y) mod 2^32)).
  { apply (compute _ _ H _ _ _ _ _ _ A).
    unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in E,F. rewrite E,F.
    change (value 32 (Z.land (((x mod 2^32+y mod 2^32) mod 2^32) mod 2^32) (Z.ones 32))
          = value 32 ((x+y) mod 2^32)).
    rewrite Z.land_ones, !Z.mod_mod, (Z.mod_small _ _ X), (Z.mod_small _ _ Y) by lia. reflexivity. }
  unfold word. now rewrite (WbBase.observed_pin _ _ _ _ _ R).
Qed.
Theorem reference : word st 224391 = address (word st 224331) (word st 208710).
Proof.
  destruct (align _ (PhysicalPc.get _ _ H 224331 32 160 15 ltac:(vm_compute;auto))) as [X B].
  exact (sum 224391 163 182 aligned offset32 _ _ ltac:(vm_compute;reflexivity) (conj B X) delta).
Qed.
End Circuit.
Lemma fixed x : 0<=x<2^32 -> x mod 4 = 0 ->
  PhysicalPc.base x = x /\ forall c, address x c = x.
Proof.
  intros B A. assert (P : PhysicalPc.base x = x) by (unfold PhysicalPc.base;pose proof (Z.div_mod x 4 ltac:(lia));lia).
  split;[exact P|]. intro c. unfold address. rewrite A,P. change ((x+0) mod 2^32 = x).
  rewrite Z.add_0_r. now apply Z.mod_small.
Qed.
End Tvec.
