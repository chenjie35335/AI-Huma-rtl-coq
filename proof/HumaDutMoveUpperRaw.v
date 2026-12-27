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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPacket HumaDutRobDoneIssue
 HumaDutNpcNextHistory HumaDutNpcNextOrigin HumaDutNpcNextPort HumaDutNpcNextLife
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
From Huma Require Import HumaDutReadZero HumaDutExAluWinner HumaDutPrfEdge HumaDutPc.
From Huma Require Import HumaDutNpcNextDirect HumaDutNpcNextIndirect HumaDutNpcNextField HumaDutNpcNextImm
  HumaDutStatusBits HumaDutExMulProduct HumaDutLoadHistory HumaDutPclenDecode HumaDutPclenIdu HumaDutMatchDecodeBus.
From Huma Require Import HumaDutNpcDeepFormats HumaDutNpcDeepVector HumaDutArb HumaDutArbGate
  HumaDutStqFastTypeTree HumaDutStqFastTypePins HumaDutStqFastTypeGate HumaDutStqFastTypeEval
  HumaDutGprPositiveBit HumaDutMatchFtqLogic.
From Huma Require Import HumaDutNpcDeepDecode HumaDutNpcDeepPins HumaDutStqFastTypeAlu
 HumaDutSeqFetch HumaDutGprOpPins HumaDutGprPositiveOp HumaDutTrapLogic HumaDutGprPositivePins.
From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutMoveImmediate HumaDutMoveRaw HumaDutNpcDeepSrcRaw HumaDutNpcDeepSrcFlow.
Module MoveUpperRaw.
Import ReadZero NpcDeepVector StqFastTypeTree StqFastTypeGate StqFastTypeEval.
Definition u k:=k=23 \/ k=55.
Definition mode k:=if k=?23 then 467969 else 493057.
Lemma wires i k : (i<8)%nat -> u k ->
 let v:=bits (StqFastTypePins.port i) in exact_at v k=true /\ eval_at v k=mode k.
Proof. intros I [->| ->];do 8 (destruct i;[vm_compute;split;reflexivity|]);lia. Qed.
Lemma fields d st i:observed d st -> (i<8)%nat ->
 let x:=StqFastTypePins.port i in let q:=queue x in
 u (code st q) -> accepts st q=true ->
 word st (id (raw x))=3 /\
 (word st (id (NpcDeepSrcFlow.pin i))=0 \/ word st (id (MoveRaw.out (MoveRaw.lane i)))=0).
Proof.
 intros H I x q K Accepted.
 destruct (wires i _ I K) as [D R]. fold x in D,R.
 assert (S:Z.shiftr (eval_at (bits x) (code st q)) 17=3) by (rewrite R;destruct K as [->| ->];reflexivity).
 destruct (MoveImmediate.decoded _ _ i (code st q) H I eq_refl Accepted D S)
   as (T&E&Q&U&V).
 split;[exact T|]. fold x q in T,E,Q,U,V. rewrite R in E. destruct K as [K|K];rewrite K in E.
 - left.
   assert (B:Z.testbit (word st (id (root (bits x)))) 15=false).
   { apply (f_equal (fun v=>Z.testbit v 15)) in E. cbv beta in E. unfold observe in E.
     rewrite !Z.land_spec in E. change (Z.testbit (word st (id (root (bits x)))) 15 && true=false) in E.
     now rewrite andb_true_r in E. }
   pose proof (GprPositiveBit.tap _ _ H _ 22 15 _ U ltac:(lia) ltac:(lia) B) as Y.
   apply (MatchFtqBus.same d st _ 1 0). split;[lia|].
   exact (TrapLogic.band _ _ H _ _ _ _ _ false true (NpcDeepSrcRaw.circuit _ I) Y V).
 - right.
   assert (B:Z.testbit (word st (id (root (bits x)))) 9=true).
   { apply (f_equal (fun v=>Z.testbit v 9)) in E. cbv beta in E. unfold observe in E.
     rewrite !Z.land_spec in E. change (Z.testbit (word st (id (root (bits x)))) 9 && true=true) in E.
     now rewrite andb_true_r in E. }
   pose proof (GprPositiveBit.tap _ _ H _ 22 9 _ U ltac:(lia) ltac:(lia) B) as G.
   destruct (MoveRaw.checked _ I) as (M&A&_). fold x q in M.
   destruct (good_tap d st H 5 (t q 43 26) ltac:(lia)
     ltac:(split;[exact Q|cbn [t offset size];lia])) as [_ Y].
   assert (Z:ev d st (op (MoveRaw.mid (MoveRaw.lane i)))=value 6 0).
   { apply (compute _ _ H _ _ _ _ _ _ M).
     apply Pack.resize_same;[lia|lia|].
     unfold ev,MoveRaw.source_reg,join,RV.cast in *. cbn [evalExpr sfbits]. rewrite G. try rewrite Y. reflexivity. }
   apply (MatchFtqBus.same d st _ 6 0). split;[lia|].
   apply (compute _ _ H _ _ _ _ _ _ A). apply Pack.resize_same;[lia|lia|].
   unfold ev,band,MoveRaw.dup,op,join,node,RV.cast in *. cbn [evalExpr sfbits].
   unfold PhysicalGuard.read in V. cbn [evalExpr] in Z. fold x. rewrite Z,V. reflexivity.
Qed.
End MoveUpperRaw.
