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
From Huma Require Import HumaDutNpcDeepLdCut HumaDutNpcDeepLdBrPush HumaDutWbRobEnqueue
 HumaDutStqFastTypeQBOr HumaDutStqFastTypeQBDispatch HumaDutStqFastTypeQBTrace HumaDutStqFastTypeQBGrantAt
 HumaDutNpcDeepTagMarked HumaDutNpcDeepMaskBase HumaDutNpcDeepLifeWait HumaDutRobDoneRecovery
 HumaDutRobDoneHistory HumaDutRobDoneOccupancy HumaDutRobDoneProgress.
From Huma Require Import HumaDutNpcDeepLdBrLive HumaDutNpcDeepLdBrControl HumaDutNpcDeepLdPolicy
 HumaDutNpcDeepLdFlow HumaDutNpcDeepLdBound HumaDutNpcDeepPartGeneration HumaDutStqFastTypeQPlain
 HumaDutRobDoneIndex HumaDutRobDonePhysical HumaDutRobDone HumaDutRobDoneSpan
 HumaDutWbRobCapture HumaDutWbRobExpected HumaDutWbRobTransition HumaDutWbRobGroup HumaDutWbRobClass
 HumaDutMatchDispatch HumaDutLdOwnerRank HumaDutLdOwnerOrigin HumaDutLdOwnerMatrixRead HumaDutLdOwnerShift.
Module NpcDeepLdG0.
Import ReadZero WbRobGroup NpcNextExpect MatchDispatch.
Definition request m g :=
 drives (L (Stq.id (LdOwnerRank.source m)) (Stq.pg (LdOwnerRank.source m)) (Stq.ix (LdOwnerRank.source m))) 1
  (la (tap_expr 1 (Tap 235779 8 (Some (Z.of_nat m)) 848 1138)) (op (load g))).
Lemma nth_rel {X Y} (P:X->Y->Prop) xs ys:Forall2 P xs ys ->
 forall i x y,nth_error xs i=Some x -> nth_error ys i=Some y -> P x y.
Proof.
 induction 1;intros [|i] a b U V;try discriminate.
 - inversion U;inversion V;subst;assumption.
 - exact (IHForall2 _ _ _ U V).
Qed.
Lemma layout m:(m<8)%nat -> exists q g,
 wired (WbRobEnqueue.lane m) q /\ certified (WbRobEnqueue.lane m) q g /\ request m g.
Proof.
 intro B. assert (A:exists q g,nth_error routes m=Some q /\ nth_error stages m=Some g /\
   nth_error dispatch m=Some (WbRobEnqueue.lane m) /\
   nth_error (List.combine dispatch routes) m=Some (WbRobEnqueue.lane m,q) /\ request m g).
 { do 8 (destruct m;[eexists;eexists;split;[reflexivity|];split;[reflexivity|];split;[reflexivity|];split;[reflexivity|vm_compute;reflexivity]|]);lia. }
 destruct A as (q&g&Q&G&M&N&R). exact (ex_intro _ q (ex_intro _ g
  (conj (nth_rel _ _ _ NpcNextExpect.checked _ _ _ M Q)
    (conj (nth_rel _ _ _ WbRobGroup.checked _ _ _ N G) R)))).
Qed.
Lemma expect d st m : observed d st -> (m<8)%nat -> LdOwnerRank.req st m=true ->
 Z.testbit (WbRobExpected.mask st (WbRobEnqueue.lane m)) 0 = true.
Proof.
 intros H B A. destruct (layout m B) as (q&g&W&V&T).
 apply (WbRobClass.mask _ _ _ _ H W).
 destruct V as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & F & U & D & Q & L).
 pose proof (tap_bit _ _ H _ _ _ U) as Y.
 pose proof (RobFlags.bit_at d st H (Tap 235779 8 (Some (Z.of_nat m)) 848 1138)
   ltac:(split;[vm_compute;auto|cbn [offset size];lia])) as R.
 pose proof (logical _ _ H _ _ _ _ _ T R Y) as C.
 cbn [ReadZero.id] in C. unfold LdOwnerRank.req,StqWrite.flag_of in A. rewrite (ReadRoute.bit_value _ _ _ _ C) in A.
 apply andb_true_iff in A as [_ A]. rewrite A in Y.
 pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ D (tap_bit _ _ H _ _ _ (width_of _ _ _ F)) Y) as P.
 rewrite orb_true_r in P.
 assert (First:PhysicalGuard.read d st (id (first g)) true).
 { apply (compute _ _ H _ _ _ _ _ _ Q).
   unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr].
   unfold PhysicalGuard.read in P. rewrite P. reflexivity. }
 apply (compute _ _ H _ _ _ _ _ _ L).
 unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr].
 unfold PhysicalGuard.read in First. rewrite First. reflexivity.
Qed.
End NpcDeepLdG0.
