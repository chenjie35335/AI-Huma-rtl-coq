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
From Huma Require Import HumaDutNpcDeepRelay HumaDutNpcNextRead HumaDutNpcNextTable
 HumaDutNpcNextStage HumaDutNpcNextCapture HumaDutNpcNextReplay HumaDutNpcNextPorts
 HumaDutNpcNextPending HumaDutPrfEdge HumaDutRobDonePhysical HumaDutRobDoneProgress HumaDutStq HumaDutNpc.
From Huma Require Import HumaDutNpcDeepRecord HumaDutNpcNextImm HumaDutNpcNextField HumaDutNpcNextControl
 HumaDutPclenDecode HumaDutLoadHistory HumaDutSeqTotal HumaDutSeqCompare.
From Huma Require Import HumaDutNpcDeepDecision HumaDutPclenQueue HumaDutMatchReplay HumaDutMatchRobPath
 HumaDutPclenSharedNext HumaDutModeNextPolicy HumaDutChecker HumaDutNoWrite HumaDutFetchLine HumaDutRdStep
 HumaDutIrqExact HumaDutIrqPolicy HumaDutSlotsBank0 HumaDutCapture0 HumaDutEdgeRetire HumaDutMemStep HumaDutLdEnable HumaDutRedirect.
From Huma Require Import HumaDutNpcDeepPulse HumaDutNpcDeepQuiet HumaDutNpcDeepQueue.
From Huma Require Import HumaDutNpcDeepProtect.
From Huma Require Import HumaDutNpcDeepAgree HumaDutNpcDeepExposed.
From Huma Require Import HumaDutNpcDeepFtq HumaDutNpcDeepRob HumaDutNpcDeepRaw HumaDutStqFastTypeLink.
From Huma Require Import HumaDutGprPositiveMask HumaDutReadZero HumaDutGprPermitPins HumaDutWbRobMask HumaDutNpcDeepIqTree HumaDutPc HumaDutMatchFtqLogic HumaDutNpcDeepFlow HumaDutNpcDeepInverse HumaDutMatchDecodeBus.
Module NpcDeepIqBranch.
Import ReadZero GprPermitFast MatchExtract.
Record pins := Pins {kind:link; jal:link; jalr:link; jump:link; br:link}.
Definition ps:=[2;3;17;18;19;20;21;67;848]%nat.
Definition rows:=[Pins (L 235518 848 877) (L 276599 2 427) (L 276600 2 428) (L 223092 17 341) (L 276573 67 442);
Pins (L 235553 848 912) (L 276533 2 642) (L 276534 2 643) (L 223113 18 31) (L 276509 67 462);
Pins (L 235588 848 947) (L 276470 2 863) (L 276471 2 864) (L 223134 18 139) (L 276444 67 482);
Pins (L 235623 848 982) (L 276409 2 1090) (L 276410 2 1091) (L 223156 19 40) (L 276385 67 502);
Pins (L 235658 848 1017) (L 276348 2 1323) (L 276349 2 1324) (L 223176 19 148) (L 276324 67 522);
Pins (L 235693 848 1052) (L 276286 3 162) (L 276287 3 163) (L 223195 20 55) (L 276262 67 542);
Pins (L 235728 848 1087) (L 276239 3 407) (L 276240 3 408) (L 223216 20 163) (L 276214 67 562);
Pins (L 235763 848 1122) (L 276181 3 655) (L 276182 3 656) (L 223236 21 68) (L 276157 67 580)].

Definition lane i := nth i rows (hd (Pins (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0)) rows).
Definition verify f b :=
 shape_b f (kind b) 5 &&
 drives_b f (jal b) 1 (VExprBinOp VBinEq (op (kind b)) (RV.lit 5 1)) &&
 drives_b f (jalr b) 1 (VExprBinOp VBinEq (op (kind b)) (RV.lit 5 2)) &&
 drives_b f (jump b) 1 (VExprBinOp VBinLOr (op (jal b)) (op (jalr b))).
Lemma certified : forallb (verify (WbRobMask.cache ps)) rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma muxed i : (i<8)%nat ->
 let b:=lane i in drives (br b) 1 (VExprCond (op (jump b)) (RV.lit 1 0) (RV.lit 1 1)).
Proof. intro I. do 8 (destruct i;[vm_compute;reflexivity|]);lia. Qed.
Lemma coords i : (i<8)%nat -> id (kind (lane i))=NpcDeepFlow.ren NpcDeepFlow.Kind i /\
 id (br (lane i))=NpcDeepIqTree.branch i.
Proof. intro I. do 8 (destruct i;[split;reflexivity|]);lia. Qed.
Section Compare.
Variables d st:State.
Hypothesis H:observed d st.
Lemma equal k w e f x y :
  drives k 1 (VExprBinOp VBinEq e f) ->
  good d st w e x -> good d st w f y -> PhysicalGuard.read d st (id k) (x =? y).
Proof.
  intros T [X A] [Y C]. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in A,C. rewrite A,C.
  change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z ((x mod 2^w) =? (y mod 2^w))))) =
    value 1 (Z.b2z (x =? y))).
  rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Y). destruct (x =? y); reflexivity.
Qed.
End Compare.
Lemma signal d st i : observed d st -> (i<8)%nat ->
 let v:=NpcDeepFlow.rb NpcDeepFlow.Kind st i in
 (cut (word st (NpcDeepIqTree.branch i)) 0 1=?1)=negb ((v=?1)||(v=?2)).
Proof.
 intros H I v. destruct (coords _ I) as [K B].
 assert (C:verify (WbRobMask.cache ps) (lane i)=true) by
   (apply (proj1 (forallb_forall _ _) certified);apply nth_In;exact I).
 unfold verify in C. rewrite !andb_true_iff in C. destruct C as (((U&A)&D)&T).
 pose proof (PhysicalPc.get _ _ H _ _ _ _ (GprPositiveMask.width _ _ _ U)) as V.
 assert (F:v=word st (id (kind (lane i)))).
 { unfold v,NpcDeepFlow.rb. rewrite <- K. change (bitSlice (word st (id (kind (lane i)))) 0 5=word st (id (kind (lane i)))).
   rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.pow_0_r,Z.div_1_r. exact (Z.mod_small _ _ (proj1 V)). }
 rewrite F,<-B.
 pose proof (equal _ _ H _ 5 _ _ _ 1 (GprPositiveMask.extract _ _ _ _ A) V
  ltac:(split;[lia|reflexivity])) as J.
 pose proof (equal _ _ H _ 5 _ _ _ 2 (GprPositiveMask.extract _ _ _ _ D) V
  ltac:(split;[lia|reflexivity])) as Q.
 pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ (GprPositiveMask.extract _ _ _ _ T) J Q) as S.
 pose proof (LoadLogic.mux _ _ H _ _ _ 1 _ _ _ _ 0 1
  (muxed _ I) ltac:(lia) S ltac:(split;[lia|reflexivity]) ltac:(split;[lia|reflexivity])) as Z.
 rewrite (MatchFtqBus.same _ _ _ _ _ Z).
 destruct ((word st (id (kind (lane i)))=?1)||(word st (id (kind (lane i)))=?2));reflexivity.
Qed.
End NpcDeepIqBranch.
