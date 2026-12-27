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
Module ShiftRef.
Import Sequential.
Inductive kind:=SLL|SRL|SRA.
Definition code c:=match c with SLL=>1|_=>5 end.
Definition top c:=match c with SRA=>32|_=>0 end.
Definition encoding x (imm:bool) c:=
 x mod 128=(if imm then 19 else 51) /\ bitSlice x 12 15=code c /\ bitSlice x 25 32=top c.
Definition result c x n:=(match c with
 | SLL=>Z.shiftl x n | SRL=>Z.shiftr x n | SRA=>Z.shiftr (SeqCompare.signed x) n end) mod 2^32.
Definition rate (imm:bool):=if imm then Tap 21386 32 (Some 0) 465 217 else Tap 215215 32 (Some 0) 826 229.
Definition pin (imm:bool) c:=match c with
 | SLL=>if imm then Result.P 28933 826 307 else Result.P 36609 826 347
 | SRL=>if imm then Result.P 30473 826 308 else Result.P 46142 826 349
 | SRA=>if imm then Result.P 31984 826 309 else Result.P 48894 826 350 end.
Definition selected imm c:=let p:=pin imm c in match c with
 | SLL=>Result.Wide p
 | _=>Result.Normal (Tap (Result.id p) 32 None (Result.pg p) (Result.ix p)) end.
Definition lhs:=node 215200.
Definition expr imm c:=let b:=tap_expr 5 (rate imm) in match c with
 | SLL=>VExprBinOp VBinShl (join 63 32 (RV.lit 31 0) lhs)
   (VExprCond (VExprBinOp VBinLt b (RV.lit 32 63)) b (RV.lit 32 63))
 | SRL=>VExprBinOp VBinShr lhs b
 | SRA=>VExprBinOp VBinSar (Select.sign lhs) b end.
Definition width c:=match c with SLL=>63|_=>32 end.
Lemma pins imm c: Result.drives (pin imm c) (width c) (expr imm c) /\
 Result.atw (pin imm c) (width c) /\ proper 5 (rate imm).
Proof. destruct imm,c;vm_compute;repeat constructor;discriminate. Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma read imm c :
 ResultPath.payload st (selected imm c)=result c (word st 215200) (pick st 5 (rate imm)).
Proof.
 destruct (pins imm c) as (D & P & T).
 destruct (get _ _ H 215200 32 826 228 ltac:(vm_compute;auto)) as [A B].
 destruct (good_tap _ _ H 5 _ ltac:(lia) T) as [N E].
 set (x:=word st 215200) in *. set (n:=pick st 5 (rate imm)) in *.
 assert (R:rd d st (Result.id (pin imm c))=value (width c)
   (match c with SLL=>Z.shiftl x n mod 2^63|_=>result c x n end)).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ D).
   destruct c;unfold ev,expr,lhs,Select.sign,node,RV.resize,RV.cast;cbn [evalExpr sfbits];unfold ev in E; unfold rd in B.
   - pose proof (join_value d st 31 32 (RV.lit 31 0) (node 215200) 0 x ltac:(lia) ltac:(lia) eq_refl B) as V.
     assert (L:parts 0 x 31 32=x).
     { unfold parts. change (Z.lor 0 (x mod 2^32)=x). rewrite Z.lor_0_l. exact (Z.mod_small _ _ A). }
     rewrite L in V. unfold node,ev in V. change (31+32) with 63 in V. rewrite V,E.
     assert (C:szBLt (Build_SZ n 5 false) (Build_SZ 63 32 false)=Build_SZ 1 1 false).
     { change (Build_SZ (Z.b2z (n mod 2^5 <? 63)) 1 false=Build_SZ 1 1 false).
       rewrite (Z.mod_small _ _ N),(proj2 (Z.ltb_lt n 63) ltac:(lia)). reflexivity. }
     assert (Lit:ev d st (RV.lit 32 63)=value 32 63) by reflexivity.
     unfold ev in Lit. rewrite Lit. cbn [value bits hbits binOpFunc sz_b_lt SZ_sz_ops].
     rewrite C.
     change (value 63 (Z.land ((Z.shiftl (x mod 2^63)
        (n mod 2^5) mod 2^63) mod 2^63) (Z.ones 63))=value 63 (Z.shiftl x n mod 2^63)).
     rewrite Z.land_ones,(Z.mod_small _ _ N),(Z.mod_small x (2^63)) by lia.
     rewrite !Z.mod_mod by lia. reflexivity.
   - rewrite E,B.
     change (value 32 (Z.land ((Z.shiftr (x mod 2^32) (n mod 2^5) mod 2^32) mod 2^32) (Z.ones 32))=value 32 (result SRL x n)).
     rewrite Z.land_ones,(Z.mod_small _ _ A),(Z.mod_small _ _ N),!Z.mod_mod by lia. reflexivity.
   - rewrite E,B.
     change (value 32 (Z.land (signExtend 32 (Z.shiftr (signExtend 32 (x mod 2^32)) (n mod 2^5) mod 2^32) mod 2^32) (Z.ones 32))=value 32 (result SRA x n)).
     rewrite Z.land_ones,ExDivRefArith.norm,(Z.mod_small _ _ A),(Z.mod_small _ _ N),!Z.mod_mod by lia. reflexivity.
 }
 pose proof (proj2 (get _ _ H _ _ _ _ P)) as G. rewrite G in R.
 injection R as Q.
 destruct c.
 - change (word st (Result.id (pin imm SLL)) mod 2^32=Z.shiftl x n mod 2^32).
   rewrite Q,Z.mod_mod_divide by (exists (2^31);reflexivity). reflexivity.
 - exact Q.
 - exact Q.
Qed.
End Circuit.
End ShiftRef.
