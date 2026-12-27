From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutExAlu HumaDutExMulProducer HumaDutExMulRetire
 HumaDutStatusBits HumaDutArbHistory HumaDutGprData HumaDutFetchLine HumaDutCsrEvent.
From Huma Require Import HumaDutExAluEnable HumaDutExAluIssue HumaDutExAluGpr HumaDutExMulPermit
 HumaDutExMulDispatch HumaDutExMulIssue HumaDutExMulMask HumaDutExAluPath3 HumaDutExAluExecute3.
From Huma Require Import HumaDutExAluDispatch0 HumaDutExAluDispatch1 HumaDutExAluDispatch2 HumaDutExAluDispatch3
 HumaDutExMulWinner HumaDutExMulResult HumaDutExMulCapture HumaDutCapture HumaDutStqWrite HumaDutArbKill HumaDutCsrIrq HumaDutExDiv HumaDutExDivWin HumaDutExMul HumaDutStqFastTypeQBHeldDecode HumaDutStqFastTypeQBHeldClass HumaDutPack.
Module StqFastTypeQBHeldDisjoint.
Import ExMulMask ExMulCapture ExMulDispatch StatusBits.

Import ExAluEnable StqFastTypeQBHeldDecode StqFastTypeQBHeldClass.
Definition permitted (n:Z) := n=0 \/ n=16384 \/ n=32768 \/ n=64 \/ n=16448.
Lemma available d st m p l w a n : observed d st -> wired p -> choices p l ->
 drives w 17 (VExprBinOp VBinBAnd (op m) (vector l)) ->
 drives a 1 (VExprUniOp VUniOr (op w)) ->
 Select.good d st 17 (op m) n -> permitted n ->
 flag st (id (fire p))=true -> flag st (id a)=false.
Proof.
 intros H P C W A [N V] U F.
 destruct (alu _ _ H _ P F) as [_ [X Y]].
 destruct (bits _ X Y) as (B&D&E&G).
 assert (K:Z.land n (hot (which st p))=0).
 { destruct U as [->|[->|[->|[->| ->]]]];try assumption;reflexivity. }
 assert (T:0<=hot (which st p)<2^17) by (apply (StatusBits.bound _ _ 1 16);lia).
 pose proof (hot_ok _ _ _ _ H P C) as Q.
 assert (Z:rd d st (id w)=value 17 0).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ W).
   apply Pack.resize_same;[lia|lia|].
   unfold ev. cbn [evalExpr]. fold (ev d st). rewrite V,Q.
   change (value 17 (Z.land ((n mod 2^17) mod 2^17) ((hot (which st p) mod 2^17) mod 2^17))=value 17 0).
   rewrite !Z.mod_mod,(Z.mod_small _ _ N),(Z.mod_small _ _ T),K by lia. reflexivity. }
 apply (ReadRoute.bit_value d st _ false).
 apply (Frame.compute _ _ H _ _ _ _ _ _ A).
 unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in Z. rewrite Z. reflexivity.
Qed.
End StqFastTypeQBHeldDisjoint.
