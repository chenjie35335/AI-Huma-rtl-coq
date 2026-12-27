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
From Huma Require Import HumaDutCsrPathVector.
From Huma Require Import HumaDutReadTree HumaDutGprLastImmPins HumaDutCsrNormalImmediate HumaDutMatchExtract.
From Huma Require Import HumaDutCsrPathClass HumaDutCsrPathId.
From Huma Require Import HumaDutCsrPathClassRaw HumaDutGprPermitPins HumaDutGprPositivePins HumaDutGprPermitTree.
From Huma Require Import HumaDutCsrPathMark HumaDutPipelineSeipVector.
From Huma Require Import HumaDutPipelineIllegalBus HumaDutPipelineIllegalFlow HumaDutPipelineSeipKnownBus HumaDutRobFlags.
From Huma Require Import HumaDutWbRobMask HumaDutPipelineIllegalRaw HumaDutLoadAddress HumaDutStqFastTypeCert HumaDutGprPositiveBit.
From Huma Require Import HumaDutPipelineMajorPins.
Module PipelineMajorRaw.
Import PipelineIllegalRaw PipelineMajorPins ReadZero StqFastTypeTree StqFastTypeGate StqFastTypeEval.
Lemma raw_type d st i:observed d st -> (i<8)%nat ->
 let q:=queue (StqFastTypePins.port i) in
 ~In (code st q) [3;15;19;23;35;51;55;99;103;111;115;47] -> accepts st q=true ->
 PhysicalGuard.read d st (PipelineIllegalFlow.raw i) true.
Proof.
 intros H I q N Good. set (x:=StqFastTypePins.port i) in *.
 destruct (StqFastTypePins.each _ I) as (Q & T & A0 & D0 & _). fold x q in Q,T,A0,D0.
 destruct (PipelineMajorPins.layout _ I) as (M & Red & J).
 pose proof cert as C. rewrite forallb_forall in C.
 destruct (zero d st H q Q N _ (pack i) (C i (ltac:(apply in_seq;lia)))) as [_ E].
 assert (Red0:PhysicalGuard.read d st (id (red i)) false).
 { apply (compute _ _ H _ _ _ _ _ _ Red). unfold ev,RV.resize,RV.cast. cbn [evalExpr].
   unfold ev in E. rewrite E. reflexivity. }
 assert (Uhi:PhysicalGuard.read d st (id (hi i)) true).
 { apply (compute _ _ H _ _ _ _ _ _ J). unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr].
   unfold PhysicalGuard.read in Red0. rewrite Red0. reflexivity. }
 pose proof (PipelineMajorPins.set d st H q (bits x) _ T M Uhi) as F.
 destruct (PipelineIllegalRaw.layout _ I) as (U0&U1&U2&U3&U4&R0).
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ U2)) as Force.
 assert (U:atwidth (root (bits x)) 22).
 { destruct (bits x);cbn [tree root] in T |- *;
   [|destruct T as (_ & _ & _ & T)|destruct T as [_ [_ T]]];exact (width_of _ _ _ T). }
 assert (V:PhysicalGuard.read d st (id (valid x)) (accepts st q)).
 { destruct (good_tap d st H 1 (t q 43 10) ltac:(lia)
      ltac:(split;[exact Q|cbn [t offset size];lia])) as [K0 R].
   apply (compute _ _ H _ _ _ _ _ _ A0). fold q.
   unfold ev,RV.resize,RV.cast,accepts in *. cbn [evalExpr sfbits]. rewrite R.
   destruct (bool1 _ K0) as [b Z]. rewrite Z. destruct b;reflexivity. }

 rewrite Good in V.
 set (l:=root (bits x)).
 pose proof (GprPositiveBit.tap _ _ H l 22 8 _ U ltac:(lia) ltac:(lia) F) as Bit.
 pose proof (RobFlags.either d st H (Result.P (id (combined (taps i))) (page (combined (taps i))) (idx (combined (taps i))))
   _ _ true _ U3 Bit Force) as Combine.
 rewrite orb_true_l in Combine.
 rewrite <-R0. exact (TrapLogic.band _ _ H _ _ _ _ _ true true U4 Combine V).
Qed.
End PipelineMajorRaw.
