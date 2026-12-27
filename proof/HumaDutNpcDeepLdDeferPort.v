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
From Huma Require Import HumaDutNpcDeepGate HumaDutNpcDeepRelay HumaDutExMulMask.
From Huma Require Import HumaDutNpcDeepPacket.
From Huma Require Import HumaDutNpcDeepPartWinner HumaDutNpcDeepJointOther HumaDutNpcNextLowTable HumaDutNpcNextGates
 HumaDutNpcNextOther HumaDutWbRob HumaDutWbRobSelect HumaDutWbRobLanes HumaDutWbRobLoadRows HumaDutWbRobLoadFire
 HumaDutWbRobRest HumaDutWbRobEdge HumaDutNpcDeepJointIsolation HumaDutNpcNextPending.
From Huma Require Import HumaDutNpcDeepPartLoad HumaDutExLoadMux HumaDutExLoadPaths
 HumaDutSqNextSignals HumaDutSqNextMonitors HumaDutLdOwnerLive HumaDutLdOwnerRead HumaDutLdOwnerUnique
 HumaDutLdOwnerHistory HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutSqNextDispatch HumaDutNpcNextDispatch
 HumaDutNpcNextExpect HumaDutNpcDeepJointSilent.
From Huma Require Import HumaDutExLoadArray HumaDutLdOwnerUpdate HumaDutNpcDeepLifeWindow
 HumaDutMatchDecodeBus HumaDutSqNextGeneration HumaDutPipelineOrigin HumaDutNpcDeepLdOrigin
 HumaDutExLoadAgHistory HumaDutExLoadAgUpdate HumaDutExLoadAgSelect HumaDutExLoadAgFinal HumaDutExLoadAgPath.
From Huma Require Import HumaDutNpcDeepLdGate HumaDutNpcDeepLdState HumaDutNpcDeepLdWindow
 HumaDutNpcDeepLdFlush HumaDutNpcDeepLdEval HumaDutLdOwnerPins HumaDutStq HumaDutStqUpdate HumaDutNpcBankCheck HumaDutResultCheck.
From Huma Require Import HumaDutLdOwnerPaths HumaDutLdOwnerMux HumaDutLdOwnerEnable HumaDutLdOwnerWinner
 HumaDutLdOwnerMatrix HumaDutLdOwnerClass HumaDutLdOwnerMatrixRead HumaDutLdOwnerOrigin HumaDutLdOwnerShift
 HumaDutWbRobMask HumaDutStqFastTypeQBMatrix HumaDutStqFastTypeQBOr HumaDutStqFastTypeQBDispatch
 HumaDutWbRobEnqueue HumaDutRobDoneDispatch HumaDutNpcDeepLdCut.
Import Stq StqUpdate StqWrite LdOwnerPaths LdOwnerMux LdOwnerMatrix LdOwnerClass LdOwnerMatrixRead LdOwnerShift.
From Huma Require Import HumaDutExLoadObserver HumaDutExLoadQueue HumaDutExLoadFinal HumaDutExLoadResponse.
Module NpcDeepLdDeferPort.
Import SqNextSensors SqNextSignals.
Record route:=Route { pre:pin; allow:pin; drop:pin; held:pin; prelr:pin; lr:pin;
 premm:pin; mm:pin; spec:pin; pf:pin; first:pin }.
Definition plans:=[Route (Pin 53492 510 1174) (Pin 57568 510 1172) (Pin 282513 508 474) (Pin 95672 505 485) (Pin 95670 504 527) (Pin 95671 502 500) (Pin 95668 503 782) (Pin 95669 502 499) (Pin 95667 502 932) (Pin 95678 502 503) (Pin 95665 502 498);Route (Pin 53485 510 1177) (Pin 57557 510 1175) (Pin 282537 508 478) (Pin 95630 505 490) (Pin 95627 504 569) (Pin 95629 502 515) (Pin 95625 503 825) (Pin 95626 502 514) (Pin 95624 503 36) (Pin 95638 502 518) (Pin 95622 502 513);Route (Pin 53477 510 1180) (Pin 57546 510 1178) (Pin 282564 508 482) (Pin 95588 505 495) (Pin 95586 504 611) (Pin 95587 502 530) (Pin 95584 503 868) (Pin 95585 502 529) (Pin 95582 503 175) (Pin 95595 502 533) (Pin 95581 502 528);Route (Pin 53470 510 1184) (Pin 57535 510 1181) (Pin 282591 508 486) (Pin 95545 505 500) (Pin 95542 504 653) (Pin 95544 502 545) (Pin 95540 504 27) (Pin 95541 502 544) (Pin 95539 503 314) (Pin 95553 502 548) (Pin 95537 502 543)].
Definition negbit p s k:=drives p 1 (VExprUniOp VUniNot (slice (packet s) 185 k 1)).
Definition andbit p a b:=drives p 1 (la (ref a) (ref b)).
Definition certified s r:=
 at_pin (pre r) 1 /\
 drives (issued s) 1 (VExprBinOp VBinBAnd (ref (pre r)) (ref (allow r))) /\
 drives (allow r) 1 (VExprUniOp VUniNeg (RV.resize 1 (ref (drop r)))) /\
 drives (drop r) 1 (VExprCond (ref (grant s)) (ref (held r)) (RV.lit 1 0)) /\
 andbit (held r) (prelr r) (lr r) /\ andbit (prelr r) (premm r) (mm r) /\ andbit (premm r) (spec r) (pf r) /\
 drives (spec r) 1 (la (ref (first r)) (slice (packet s) 185 9 1)) /\
 negbit (lr r) s 67 /\ negbit (mm r) s 69 /\ negbit (pf r) s 68 /\ negbit (first r) s 7.
Lemma checked:Forall2 certified ports plans.
Proof. do 4 (apply Forall2_cons;[vm_compute;repeat constructor|]);constructor. Qed.
Definition delay st s:=negb (field_bit st s 7) && field_bit st s 9 && negb (field_bit st s 68) &&
 negb (field_bit st s 69) && negb (field_bit st s 67).
Lemma taken d st s:observed d st -> In s ports -> flag_of st (issued s)=true -> flag_of st (grant s)=true ->
 delay st s=false.
Proof.
 intros H I A G. destruct (proj1 (Forall_forall _ _) ports_ok _ I) as (_&W&Q&_).
 assert (T:exists r,certified s r).
 { revert I. pose proof checked as V. induction V;[contradiction|].
   intros [<-|I];[eauto|auto]. }
 destruct T as (r&P&Y&N&D&B&C&E&F&J&K&L&M).
 pose proof (Stq.neg d st H _ _ _ M (sensor_bit d st H s 7 ltac:(lia) Q)) as X.
 pose proof (LdOwnerClass.both d st H _ _ _ _ _ F X (sensor_bit d st H s 9 ltac:(lia) Q)) as U.
 pose proof (Stq.conjunction d st H _ _ _ _ _ E U
    (Stq.neg d st H _ _ _ L (sensor_bit d st H s 68 ltac:(lia) Q))) as V.
 pose proof (Stq.conjunction d st H _ _ _ _ _ C V
    (Stq.neg d st H _ _ _ K (sensor_bit d st H s 69 ltac:(lia) Q))) as R.
 pose proof (Stq.conjunction d st H _ _ _ _ _ B R
    (Stq.neg d st H _ _ _ J (sensor_bit d st H s 67 ltac:(lia) Q))) as O.
 change (PhysicalGuard.read d st (id (held r)) (delay st s)) in O.
 pose proof (StqWrite.flagbit _ _ H _ W) as GA. rewrite G in GA.
 destruct (delay st s) eqn:S;[|reflexivity].
 assert (H1:PhysicalGuard.read d st (id (drop r)) true).
 { exact (proj2 (mux d st H _ _ _ _ _ _ _ true 1 0 D ltac:(lia) GA (conj (A:=0<=1<2^1) ltac:(lia) O) (conj (A:=0<=0<2^1) ltac:(lia) eq_refl))). }
 assert (H2:PhysicalGuard.read d st (id (allow r)) false).
 { apply (compute _ _ H _ _ _ _ _ _ N). unfold ev,ref,node,RV.resize,RV.cast.
   cbn [evalExpr]. unfold PhysicalGuard.read in H1. rewrite H1. reflexivity. }
 pose proof (gate_and d st H _ _ _ _ _ _ _ Y (StqWrite.flagbit _ _ H _ P) H2) as Z0.
 rewrite andb_false_r in Z0. unfold flag_of in A. rewrite (ReadRoute.bit_value _ _ _ _ Z0) in A. discriminate.
Qed.
Lemma read init env s t r q: DutTrace.legal init env s t -> LdOwnerLive.routes (fst(s t)) r q ->
 word (fst(s t)) (id (packet r))=ExLoadArray.item (fst(s t)) q.
Proof.
 intros L [a [I [E ->]]]. unfold LdOwnerRead.linked in E. rewrite E.
 assert (Q:exists x, ExLoadObserver.metadata (fst(s t)) a x).
 { revert I. pose proof (ExLoadObserver.on_trace _ _ _ _ L) as T. induction T;[contradiction|].
   intros [U|I];[subst;exists y;assumption|now apply IHT]. }
 destruct Q as [x [_ [Y _]]]. exact Y.
Qed.
End NpcDeepLdDeferPort.
