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
From Huma Require Import HumaDutResultCheck HumaDutNpcBankCheck.
From Huma Require Import HumaDutNpcDeepLdState HumaDutMatchDecodeBus.
Module PipelineLoadHeldMmPowered.
Import NpcDeepLdState ReadZero NpcBankCheck.
Theorem step init env s k q :
 DutTrace.legal init env s (S k) -> 0<=q<64 ->
 let st:=fst(s k) in let after:=fst(s(S k)) in
 MatchDecodeBus.powered (env k)=true ->
 word after (LdOwnerRead.ff q 24)=word st (id (drive_in (route q))).
Proof.
 intros L B st after A.
 pose proof (proj1 (forallb_forall _ _) checked (Z.to_nat q) ltac:(apply in_seq;lia)) as W.
 unfold NpcDeepLdState.check in W. rewrite Z2Nat.id in W by lia. cbv zeta in W.
 rewrite !andb_true_iff,Z.eqb_eq in W. destruct W as [[[X P] T] M].
 apply NpcDeepLdState.latch_ok in P. apply width_ok in T. apply drive_ok in M.
 destruct (DutEdge.at_edge _ _ _ _ L) as [f [F U]].
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 destruct (DutInput.at_edge _ _ _ _ K) as [g [G [J _]]].
 destruct (RobCapacity.reset_value _ _ _ _ K) as [b R].
 destruct (PhysicalPc.get _ _ G _ _ _ _ T) as [C D].
 pose proof (masked_value _ _ G _ 4 _ b _ M ltac:(lia) C
    (eq_trans (J _ _ _ Retire.reset_row) (proj2 R)) D) as Y.
 rewrite (proj1 (typed _ _ G _ _ _ _ (width_of _ _ _ M))) in Y.
 unfold MatchDecodeBus.powered,flag,word in A. destruct R as [_ R]. change (sfind 2 (env k)=value 1 (Z.b2z b)) in R. rewrite R in A. destruct b;[|discriminate].
 unfold after,st,word at 1. rewrite <-X,(EdgeRetire.capture _ _ _ _ _ _ _ _ _ _ F U P (width_of _ _ _ M) ltac:(lia)),Y. reflexivity.
Qed.
End PipelineLoadHeldMmPowered.
