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
Module PipelineIllegalRaw.
Import ReadZero StqFastTypeTree StqFastTypeGate StqFastTypeEval GprLastImmPins CsrPathId.
Import CsrPathMark.
Record wires:=Quad{final:link; combined:link; force:link; unknown:link; inverse:link}.
Definition lines:=[Quad (L 135182 508 795) (L 134848 506 151) (L 134847 413 98) (L 133380 407 10) (L 133371 403 424);
Quad (L 137682 509 0) (L 137345 506 175) (L 137341 413 117) (L 135942 407 34) (L 135932 403 458);
Quad (L 140165 509 9) (L 139882 506 199) (L 139876 413 136) (L 138429 407 58) (L 138428 403 492);
Quad (L 142697 509 18) (L 142432 506 223) (L 142422 414 12) (L 140916 407 82) (L 140915 403 526);
Quad (L 145224 509 27) (L 144960 506 247) (L 144957 414 31) (L 143446 407 106) (L 143438 403 560);
Quad (L 147785 509 36) (L 147455 506 271) (L 147451 414 50) (L 145964 407 130) (L 145955 404 24);
Quad (L 150269 509 45) (L 149941 507 23) (L 149934 414 69) (L 148515 407 154) (L 148508 404 58);
Quad (L 152763 509 54) (L 152477 507 47) (L 152472 414 88) (L 151036 407 178) (L 151034 404 92)].
Definition taps i:=nth i lines (Quad (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0)).
Lemma layout i:(i<8)%nat ->
 let x:=StqFastTypePins.port i in let w:=taps i in
 drives (inverse w) 1 (VExprUniOp VUniNeg (RV.resize 1 (op (snd (mark i))))) /\
 pair (unknown w) (s1 (pin i)) (inverse w) /\
 drives (force w) 1 (VExprBinOp VBinBAnd (op (unknown w)) (RV.lit 1 1)) /\
 drives (combined w) 1 (VExprBinOp VBinBOr (tap_expr 1 (t (root (bits x)) 22 8)) (op (force w))) /\
 pair (final w) (combined w) (valid x) /\ id (final w)=PipelineIllegalFlow.raw i.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor|]);lia. Qed.
Lemma raw_type d st i:observed d st -> (i<8)%nat ->
 let x:=StqFastTypePins.port i in let q:=queue x in let p:=pin i in
 let f:=pick st 3 (t q 43 23) in code st q=115 -> (Z.testbit f 0 || Z.testbit f 1)=true ->
 ~In (pick st 12 (t q 43 31)) PipelineSeipKnownBus.addresses -> accepts st q=true ->
 PhysicalGuard.read d st (PipelineIllegalFlow.raw i) true.
Proof.
 intros H I x q p f Opcode Low Known Good.
 destruct (pinout _ I) as (Member&Pair&A&Check). fold x in Check.
 destruct (StqFastTypePins.each _ I) as (Q & T & A0 & D0 & _). fold x q in Q,T,A0,D0.
 destruct (wired i I) as (_&_&G1&_). fold x q p in G1.
   assert (D:forall n,0<=n<3 -> ev d st (wirebit q (n+23))=value 1 (Z.b2z (Z.testbit f n))).
   { intros n N. apply (GprPositiveBit.tap d st H q 43 (n+23) _ Q ltac:(lia) ltac:(lia)).
     exact (eq_sym (StatusBits.field_bit (word st (id q)) 23 3 n ltac:(lia) N)). }
   assert (X:PhysicalGuard.read d st (id (t1 p)) (Z.testbit f 0 || Z.testbit f 1)).
   { apply (compute _ _ H _ _ _ _ _ _ G1).
     unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. fold (ev d st).
     change 23 with (0+23). change 24 with (1+23). rewrite (D 0 ltac:(lia)),(D 1 ltac:(lia)).
     destruct (Z.testbit f 0),(Z.testbit f 1);reflexivity. }


 rewrite Low in X.
 destruct (GprLastImmPins.verified i I) as (_&_&C&Pair1&_).
 pose proof (CsrPathMark.control d st H q _ Q C Opcode) as On.
 pose proof (TrapLogic.band d st H _ _ _ _ _ true true Pair1 On X) as PairOn.


 destruct (layout _ I) as (U0&U1&U2&U3&U4&R0).
 pose proof (TrapLogic.inv _ _ H _ _ _ _ false U0 (PipelineIllegalBus.absent _ _ _ H I Known)) as Inv.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ true true U1 PairOn Inv) as Unk.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ true true U2 Unk eq_refl) as Force.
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
 pose proof (GprPositiveBit.tap _ _ H l 22 8 _ U ltac:(lia) ltac:(lia) eq_refl) as Bit.
 pose proof (RobFlags.either d st H (Result.P (id (combined (taps i))) (page (combined (taps i))) (idx (combined (taps i))))
   _ _ _ true U3 Bit Force) as Combine.
 rewrite orb_true_r in Combine.
 rewrite <-R0. exact (TrapLogic.band _ _ H _ _ _ _ _ true true U4 Combine V).
Qed.
End PipelineIllegalRaw.
