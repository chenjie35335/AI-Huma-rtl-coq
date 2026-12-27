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
From Huma Require Import HumaDutModeDut.
Import ModeDut.
From Huma Require Import HumaDutModeTrace.
From Huma Require Import HumaDutStatusBits HumaDutStatusData HumaDutStatusGate.
From Huma Require Import HumaDutArbMerge HumaDutWbBase.
From Huma Require Import HumaDutTrapNext HumaDutCsrNormalInject.
From Huma Require Import HumaCsrChecker HumaDutIrqEnabled.
From Huma Require Import HumaDutTrapNextWrite.
From Huma Require Import HumaDutIrqPack HumaDutIrqDeleg HumaDutIrqCapture HumaDutIrqCandidates.
From Huma Require Import HumaDutTrapNextReplay.
From Huma Require Import HumaDutTrapNextIrq HumaDutCsrNormalPort HumaDutSeip.
From Huma Require Import HumaDutCsrPathWrite HumaDutIrqBits HumaDutReadZero.
From Huma Require Import HumaDutCsrPathInject.
From Huma Require Import HumaDutCsrPathStep HumaDutGrant HumaDutCsrNormalBuffer HumaDutCsrNormalHistory
 HumaDutCsrNormalReadDut HumaDutCsrNormalData LatestVisibleWrite.

From Huma Require Import HumaDutCsrNormalAlias HumaDutCsrNormalMasks HumaDutCsrNormalAligned HumaDutCsrNormalBitMatch HumaDutCsrNormalTrim HumaDutCsrNormalImmediate HumaDutCsrNormalOrigin HumaDutCsrPathCommand.
Import StatusBits IrqPack CsrNormalData CsrNormalAlias.
Local Open Scope Z_scope.

From Huma Require Import HumaDutCsrPathMachine HumaDutCsrPathSupervisor.
Import CsrPathWrite CsrNormalInject CsrNormalAligned CsrNormalBitMatch CsrNormalPort.
From Huma Require Import HumaDutCsrPathTail HumaDutCsrNormalReadHead HumaDutCsrNormalReadSelect
 HumaDutCsrNormalReadResult HumaDutCsrNormalSkip HumaDutArbBus HumaDutReclaim HumaStoreChecker
 HumaDutCsrPathBits HumaDutCsrPathZicsr HumaDutCsrNormalMisaPolicy HumaDutChecker.
Import Bus.
Local Open Scope Z_scope.
Module CsrPathView.
Import CsrNormalReadHead CsrNormalReadSelect CsrNormalReadResult.
Lemma piece x n : 0<=n -> bitSlice x n (n+1) = IrqBits.piece x n.
Proof.
 intro I. unfold IrqBits.piece. rewrite <-Reclaim.extract by lia.
 pose proof (bitSlice_bounds n (n+1) x) as B. replace (Z.max 0 (n+1-n)) with 1 in B by lia.
 change (0<=bitSlice x n (n+1)<2) in B.
 assert (bitSlice x n (n+1)=0 \/ bitSlice x n (n+1)=1) as [->| ->] by lia;reflexivity.
Qed.
Lemma delegated st : ArbBus.val st delegation = Z.land (word st 232772) 0x222.
Proof.
 change (parts (parts 0 (IrqBits.grp (bitSlice (word st 232772) 9 (9+1))) 54 4)
 (parts (IrqBits.grp (bitSlice (word st 232772) 5 (5+1)))
 (parts (bitSlice (word st 232772) 1 (1+1)) 0 1 1) 4 2) 58 6 = Z.land (word st 232772) 0x222).
 rewrite !piece,<- (IrqBits.smask 32 _ (or_intror eq_refl)) by lia.
 unfold IrqBits.sshape,IrqBits.piece.
 destruct (Z.testbit _ 1),(Z.testbit _ 5),(Z.testbit _ 9);reflexivity.
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma masked q m : 0<=m<2^32 -> good d st 32 (node 69498) q ->
  good d st 64 (node 72475) m ->
  good d st 64 (node 72492) (Z.land q m).
Proof.
  intros R X Y.
  pose proof (HumaStoreChecker.bitwise_bounded Z.land andb q m 32 Z.land_spec eq_refl
    ltac:(change (0<=32);lia) (proj1 X) R) as B.
  split;[lia|]. apply (compute _ _ H 72492 64 819 565
    (VExprBinOp VBinBAnd (wide (node 69498)) (node 72475)) _ ltac:(vm_compute;reflexivity)).
  apply resize_same;[lia|lia|]. destruct (widen d st _ _ X) as [Q Z0]. destruct Y as [M N].
  unfold ev in *. cbn [evalExpr]. rewrite Z0,N.
  change (value 64 (Z.land ((q mod 2^64) mod 2^64) ((m mod 2^64) mod 2^64)) =
    value 64 (Z.land q m)).
  rewrite !Z.mod_mod,(Z.mod_small _ _ Q),(Z.mod_small _ _ M) by lia. reflexivity.
Qed.

Lemma actual a q m : rv32 st -> enabled st a=true -> CsrNormalReadSelect.epc a=false ->
 CsrNormalReadHead.raw st=q -> CsrNormalReadHead.mask st=m -> 0<=m<2^32 ->
 CsrNormalData.prior st=Z.land q m.
Proof.
 intros M E J0 A B R0. destruct (allowed _ _ E) as [F X].
 destruct (CsrNormalReadHead.head _ _ H) as [D N]. rewrite A in D. rewrite B in N.
 pose proof (masked _ _ R0 D N) as Z0.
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
 exact (HumaStoreChecker.bitwise_bounded Z.land andb q m 32 Z.land_spec eq_refl ltac:(lia) (proj1 D) R0).
Qed.
Lemma mip : rv32 st -> enabled st 0x344=true ->
 prior st=Z.land (word st 232774) 0xaaa.
Proof.
 intros M E. pose proof (proj2 (allowed _ _ E)) as X.
 destruct (CsrPathTail.tail _ _ H X) as [Y N].
 apply (actual _ _ _ M E eq_refl);[unfold CsrNormalReadHead.raw;rewrite X;exact Y|
   unfold CsrNormalReadHead.mask;rewrite X;exact N|lia].
Qed.
Lemma sip : rv32 st -> enabled st 0x144=true ->
 prior st=Z.land (word st 232774) (Z.land (word st 232772) 0x222).
Proof.
 intros M E. pose proof (proj2 (allowed _ _ E)) as X.
 apply (actual _ _ _ M E eq_refl);[unfold CsrNormalReadHead.raw;rewrite X;reflexivity|
   unfold CsrNormalReadHead.mask;rewrite X;exact (delegated st)|apply IrqSample.bound;[lia|reflexivity]].
Qed.
End Circuit.
End CsrPathView.
