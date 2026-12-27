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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutFetchLine.

From Huma Require Import HumaDutSeqFetch HumaDutPclenShared HumaDutMatchSource
 HumaDutMatchFtqRead HumaDutMatchFtqOrigin HumaDutMatchFront HumaDutStq
 HumaDutNpcTrace HumaDutGprOrigin HumaDutGprOriginCert HumaDutGprCommit
 HumaDutGprSplit HumaDutGprTrace HumaDutNoWriteTrace HumaDutNoWrite HumaDutWb
 HumaDutGprAddr HumaDutGprData HumaDutRobFlags HumaDutRetire HumaDutCsrIrq
 HumaDutRobMask HumaDutReadTrace HumaDutStqProtocol HumaDutChecker HumaDutMatchReplay.

From Huma Require Import HumaDutSequential HumaDutStqFastOrigin HumaDutStqStaOrigin
 HumaDutStqStaWitness HumaDutStqFastCombined HumaDutStqDataVersion HumaDutStqTrace
 HumaDutSqNextReplay HumaDutSqNextPermit HumaDutSqNextGeneration HumaDutMatchRobPath
 HumaDutSqNormal HumaDutMemStep HumaDutUpstream HumaDutStoreBus HumaDutStoreTrace
 HumaDutLdStep HumaDutLdEnable HumaDutLdRefine HumaDutLoadTrace HumaDutSlotsBank2
 HumaDutCapture3 HumaDutSlotsBank3 HumaDutCapture2 HumaDutCapture1 HumaDutSlotsBank1 HumaDutNoWrite HumaDutCommit HumaDutStqFastCode HumaDutStqFastSingle HumaDutStqFastPayload HumaDutStqFastOutputs HumaDutStqFastChecker HumaDutStoreLanes
 HumaDutDestTrace HumaDutStoreDecode HumaDutStoreDecodeData HumaDutLoadAddress HumaStore HumaDutGprNoRd.
From Huma Require Import HumaDutStqFastTypeAlu  HumaDutCsrRoute HumaDutCsrNormalMasks
 HumaDutGprPositiveLookup HumaDutGprOriginCommit HumaDutStqFastTypeNormal
 HumaDutGprOriginMatch  HumaDutGprArithmetic HumaDutResultRd
 HumaDutUValue HumaDutExLoadReplay.
From Huma Require Import HumaDutMemAlign  HumaDutUpperExecution HumaDutArbReplay
 HumaDutNpcNextIndirect HumaDutNpcNextStep HumaDutSeqCompare HumaDutUpper HumaDutRdDecode
 HumaDutRdPlan HumaDutRdLookup HumaDutResult HumaDutResultPath HumaDutExAlu.
From Huma Require Import HumaDutReadZero HumaDutCompareExecution HumaDutExCompare HumaDutArb HumaDutExMulWinner HumaDutArbSources.
From Huma Require Import HumaDutExDivRefArith.
From Huma Require Import HumaDutShiftRef HumaDutStatusBits.
Module ShiftBits.
Import ShiftRef.
Definition right c:=match c with SLL=>false|_=>true end.
Definition arithmetic c:=match c with SRA=>true|_=>false end.
Definition index c i:=if right c then i else 31-i.
Definition extended c x i:=if i <? 32 then Z.testbit x (index c i)
 else arithmetic c && Z.testbit x 31.
Lemma sign_bit x j : 0<=j ->
 Z.testbit (SeqCompare.signed x) j =
 (if j <? 32 then Z.testbit x j else Z.testbit x 31).
Proof.
 intro J. unfold SeqCompare.signed. rewrite signExtend_alt_bitwise by lia.
 unfold signExtend_bitwise. change (32-1) with 31. rewrite Z.land_ones by lia.
 destruct (j <? 32) eqn:T.
 - apply Z.ltb_lt in T. destruct (Z.testbit x 31).
   + rewrite Z.lor_spec,Z.shiftl_spec_low,Z.mod_pow2_bits_low by lia. apply orb_false_r.
   + apply Z.mod_pow2_bits_low. lia.
 - apply Z.ltb_ge in T. destruct (Z.testbit x 31).
   + rewrite Z.lor_spec,Z.mod_pow2_bits_high,Z.shiftl_spec by lia.
     rewrite Z.bits_m1 by lia. reflexivity.
   + apply Z.mod_pow2_bits_high. lia.
Qed.
Lemma shift c x n i : 0<=x<2^32 -> 0<=n<32 -> 0<=i<32 ->
 Z.testbit (result c x n) i=extended c x (index c i+n).
Proof.
 intros X N I. unfold result. rewrite Z.mod_pow2_bits_low by lia.
 destruct c;unfold index,extended,index;cbn [right arithmetic].
 - destruct (31-i+n <? 32) eqn:T.
   + apply Z.ltb_lt in T. rewrite Z.shiftl_spec by lia. f_equal. lia.
   + apply Z.ltb_ge in T. rewrite Z.shiftl_spec_low by lia. reflexivity.
 - rewrite Z.shiftr_spec by lia. destruct (i+n <? 32) eqn:T;[reflexivity|].
   apply Z.ltb_ge in T. rewrite <- (Z.mod_small _ _ X) at 1.
   rewrite Z.mod_pow2_bits_high by lia. reflexivity.
 - rewrite Z.shiftr_spec,sign_bit by lia. reflexivity.
Qed.
Theorem finish c x n base out :
 0<=x<2^32 -> 0<=n<32 -> 0<=out<2^32 ->
 (forall i,0<=i<64 -> Z.testbit base i=extended c x i) ->
 (forall i,0<=i<32 -> Z.testbit out i=Z.testbit (Z.shiftr base n) (index c i)) ->
 out=result c x n.
Proof.
 intros X N O B T. apply StatusBits.bounded;[exact O|unfold result;apply Z.mod_pos_bound;lia|].
 intros i I. assert (R:0<=index c (Z.of_nat i)<32) by (unfold index;destruct (right c);lia).
 rewrite T,Z.shiftr_spec,B,shift by lia. reflexivity.
Qed.
End ShiftBits.
