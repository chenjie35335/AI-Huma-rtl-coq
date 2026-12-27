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
From Huma Require Import HumaDutCsrNormalReadHead HumaDutCsrNormalReadSelect
  HumaDutCsrNormalRead HumaDutCsrNormalSkip HumaDutCsrNormalData HumaStoreChecker
  HumaDutCsrNormalReadResult.
Import Bus.
Local Open Scope Z_scope.
From Huma Require Import HumaDutCsrPathHeld HumaDutCsrPathReadPort HumaDutCsrNormalReadView
 HumaDutCsrReadonly HumaDutCsrNormalBuffer HumaDutCsrNormalPort HumaDutCsrNormalRequest
 HumaDutRdLookup HumaDutRdPlan HumaDutRdDecode HumaDutUpper HumaDutNoWrite HumaDutUValue
 HumaDutGprAddr HumaDutResult HumaDutResultPath HumaDutCsrPathRequest HumaDutCsrNormalImmediate.
From Huma Require Import HumaDutCsrPathLookup HumaDutCsrPathPermit.
From Huma Require Import HumaDutCsrPathTrapHeld HumaDutCsrNormalPins.
From Huma Require Import HumaDutCsrPathMachineTail HumaDutCsrPathMachineHeld HumaDutCsrPathView.
From Huma Require Import HumaDutCsrPathAliasPending HumaDutCsrPathAliasWindow HumaDutCsrPathMachine HumaDutCsrPathTail HumaDutIrqPack HumaDutIrqCapture HumaDutIrqEnabled HumaDutArbBus.
Module CsrPathAliasRead.
Import CsrNormalReadHead CsrNormalReadSelect CsrNormalReadResult.
Inductive key:=SIE | SIP | MIP.
Definition address f:=match f with SIE=>260 | SIP=>324 | MIP=>836 end.
Definition value_at st f :=
 let mask:=word st 235491 in
 match f with
 | SIE=>Z.land (Z.land (word st 235486) 0x222) mask
 | SIP=>Z.land (Z.land (word st 235487) 0x222) mask
 | MIP=>word st 235487 end.
Lemma physical d st f : observed d st -> word st 53425=address f ->
 word st 57202=value_at st f.
Proof.
 intros H E. pose proof (CsrPathReadPort.bus _ _ H) as X. rewrite E in X.
 destruct f;cbn [value_at address Z.eqb Pos.eqb] in X |- *;rewrite ?Z.lor_0_l,?Z.lor_0_r in X;rewrite X.
 - pose proof (CsrPathMachine.data d st H 235486 848 845 ltac:(vm_compute;auto)) as U.
   assert (V:good d st 32 (node 235491) (word st 235491)) by exact (PhysicalPc.get _ _ H 235491 32 848 850 ltac:(vm_compute;auto)).
   exact (CsrWrite.same _ _ _ _ (CsrNormalData.wiring32 d st H 57209 8 916 _ _ (CsrNormalData.clear_bits _ _ _ _ _ _ U V)
     ltac:(vm_compute;reflexivity))).
 - pose proof (CsrPathMachine.data d st H 235487 848 846 ltac:(vm_compute;auto)) as U.
   assert (V:good d st 32 (node 235491) (word st 235491)) by exact (PhysicalPc.get _ _ H 235491 32 848 850 ltac:(vm_compute;auto)).
   exact (CsrWrite.same _ _ _ _ (CsrNormalData.wiring32 d st H 57210 8 917 _ _ (CsrNormalData.clear_bits _ _ _ _ _ _ U V)
     ltac:(vm_compute;reflexivity))).
 - reflexivity.
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma masked q m : 0<=m<2^32 -> good d st 32 (node 208552) q ->
  good d st 64 (node 72475) m ->
  good d st 64 (node 74542) (Z.land q m).
Proof.
  intros R X Y.
  pose proof (HumaStoreChecker.bitwise_bounded Z.land andb q m 32 Z.land_spec eq_refl
    ltac:(change (0<=32);lia) (proj1 X) R) as B.
  split;[lia|]. apply (compute _ _ H 74542 64 819 566
    (VExprBinOp VBinBAnd (wide (node 208552)) (node 72475)) _ ltac:(vm_compute;reflexivity)).
  apply resize_same;[lia|lia|]. destruct (widen d st _ _ X) as [Q Z0]. destruct Y as [M N].
  unfold ev in *. cbn [evalExpr]. rewrite Z0,N.
  change (value 64 (Z.land ((q mod 2^64) mod 2^64) ((m mod 2^64) mod 2^64)) =
    value 64 (Z.land q m)).
  rewrite !Z.mod_mod,(Z.mod_small _ _ Q),(Z.mod_small _ _ M) by lia. reflexivity.
Qed.


Lemma high q m : 0<=q<2^32 -> 0<=Z.land q m<2^32.
Proof.
 intros B. rewrite <- (Z.mod_small q _ B), <- Z.land_ones by lia.
 rewrite <-Z.land_assoc,(Z.land_comm (Z.ones 32)),Z.land_assoc. apply IrqSample.bound;[lia|reflexivity].
Qed.
Lemma wide_mask q m : good d st 32 (node 69498) q ->
  good d st 64 (node 72475) m ->
  good d st 64 (node 72492) (Z.land q m).
Proof.
  intros X Y. pose proof (high q m (proj1 X)) as B.
  split;[lia|]. apply (compute _ _ H 72492 64 819 565
    (VExprBinOp VBinBAnd (wide (node 69498)) (node 72475)) _ ltac:(vm_compute;reflexivity)).
  apply resize_same;[lia|lia|]. destruct (widen d st _ _ X) as [Q Z0]. destruct Y as [M N].
  unfold ev in *. cbn [evalExpr]. rewrite Z0,N.
  change (value 64 (Z.land ((q mod 2^64) mod 2^64) ((m mod 2^64) mod 2^64)) =
    value 64 (Z.land q m)).
  rewrite !Z.mod_mod,(Z.mod_small _ _ Q),(Z.mod_small _ _ M) by lia. reflexivity.
Qed.
Lemma actual a q m : rv32 st -> flag st 223308=true -> word st 216475=a -> CsrNormalReadSelect.epc a=false ->
 CsrNormalReadHead.raw st=q -> CsrNormalReadHead.mask st=m ->
 CsrNormalData.prior st=Z.land q m.
Proof.
 intros M F X J0 A B.
 destruct (CsrNormalReadHead.head _ _ H) as [D N]. rewrite A in D. rewrite B in N.
 pose proof (wide_mask _ _ D N) as Z0.
  pose proof (tap_bit _ _ H 223308 819 265 ltac:(vm_compute;auto)) as T. rewrite F in T.
  assert (G:good d st 64 (RV.lit 64 0) 0) by (split;[lia|reflexivity]).
  pose proof (mux d st H 72505 819 717 64 223308 (node 72492) (RV.lit 64 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) T Z0 G) as K.
  pose proof (tap_bit _ _ H 72518 42 269 ltac:(vm_compute;auto)) as P.
  pose proof (widen _ _ _ _ (crop _ _ H)) as W. rewrite (CsrWrite.same _ _ _ _ D) in W.
  pose proof (mux d st H 72523 819 868 64 72518 (wide cropped) (node 72505) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) P W K) as Q.
  pose proof (gate_or d st H 72537 500 219 219175 223203 _ _ ltac:(vm_compute;reflexivity)
    (CsrNormalSkip.select _ _ 219175 491 131 833 H ltac:(vm_compute;reflexivity) ltac:(lia))
    (CsrNormalSkip.select _ _ 223203 491 359 321 H ltac:(vm_compute;reflexivity) ltac:(lia))) as U.
  rewrite X in U. change (PhysicalGuard.read d st 72537 (epc a)) in U. rewrite J0 in U.
  pose proof (mux d st H 72546 820 44 64 72537 (node 72523) (node 72505) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) U Q K) as J.
  pose proof (tap_bit _ _ H 72559 94 941 ltac:(vm_compute;auto)) as R.
  rewrite (word_length _ _ H M) in R.
  destruct (mux d st H 72564 820 195 64 72559 (node 72546) (RV.lit 64 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) R J G) as [_ Y].

 change (rd d st 72564 = value 64 (Z.land q m)) in Y.
 rewrite (proj1 (typed _ _ H 820 195 72564 64 ltac:(vm_compute;auto))) in Y.
 unfold CsrNormalData.prior. unfold word at 1. rewrite Y.
 change (bitSlice (Z.land q m) 0 32=Z.land q m).
 rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.pow_0_r,Z.div_1_r. apply Z.mod_small.
 exact (high q m (proj1 D)).
Qed.

Lemma choose x : 0<=x<2^32 ->
  (if (word st 216475=?836)||(word st 216475=?324)
   then good d st 64 (node 74542) x else CsrNormalData.prior st=x) ->
 bitSlice (word st 74574) 0 32=x.
Proof.
 intros B K.
 pose proof (gate_or d st H 74569 500 212 74555 74560 _ _ ltac:(vm_compute;reflexivity)
    (BankRef.choose _ _ H 74555 491 97 836 ltac:(vm_compute;reflexivity) ltac:(lia))
    (BankRef.choose _ _ H 74560 491 98 324 ltac:(vm_compute;reflexivity) ltac:(lia))) as U.
 pose proof (widen _ _ _ _ (CsrNormalData.source d st H)) as W.
 assert (M:good d st 64 (node 74574) x).
 { destruct ((word st 216475=?836)||(word st 216475=?324)) eqn:A.
   - exact (mux d st H 74574 820 348 64 74569 (node 74542) (wide CsrNormalData.src) _ _ _
      ltac:(vm_compute;reflexivity) ltac:(lia) U K W).
   - rewrite <-K. exact (mux d st H 74574 820 348 64 74569 (node 74542) (wide CsrNormalData.src) _ _ _
      ltac:(vm_compute;reflexivity) ltac:(lia) U
      (PhysicalPc.get _ _ H 74542 64 819 566 ltac:(vm_compute;auto)) W). }
 destruct M as [_ M].
 change (rd d st 74574=value 64 x) in M.
 rewrite (proj1 (typed _ _ H 820 348 74574 64 ltac:(vm_compute;auto))) in M.
 unfold word. rewrite M. change (bitSlice x 0 32=x).
 rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.pow_0_r,Z.div_1_r. exact (Z.mod_small _ _ B).
Qed.
End Circuit.
End CsrPathAliasRead.
