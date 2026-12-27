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
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutMatchDispatch HumaDutNpcNextExpect HumaDutNpcNextCond HumaDutCsrIrq.
From Huma Require Import HumaDutWbRobGroup.
From Huma Require Import HumaDutWbRobIssue.
From Huma Require Import HumaDutWbRobClass.
From Huma Require Import HumaDutWbRobOrdinary HumaDutWbRobNonzero HumaDutWbRobEnqueue HumaDutWbRobGeneration HumaDutWbRobExecution HumaDutWbRobRetained HumaDutWbRobTransition HumaDutWbRobEdge HumaDutRobDoneIndex HumaDutStqWrite HumaDutCapture HumaDutCsrPathPendingBit HumaDutCsrPathPendingMask HumaDutCsrPathCompletion.
Module CsrPathPendingFinal.
Import WbRobNonzero WbRobRetained WbRobOrdinary MatchDispatch.
Definition main s t m := NpcNextExpect.control (StqWrite.cut (packet s t m) 109 5)=false.
Lemma one init env s k n t m :
 DutTrace.legal init env s k -> allocated_lane s k n t m ->
 ordinary s t m -> main s t m -> WbRobExecution.mask s t m=1.
Proof.
 intros L [[T _] [[M _] _]] P A.
 pose proof (prefix _ _ _ _ (S t) L ltac:(lia)) as K.
 destruct (Frame.at_edge _ _ _ _ K) as [d H].
 assert (I:In (WbRobEnqueue.lane m) dispatch) by (apply nth_In;exact M).
 apply (CsrPathPendingMask.exact_mask _ _ _ H I).
 all: destruct (proj1 (Forall_forall _ _) latches _ I) as [X Y];
     destruct (DutEdge.at_edge _ _ _ _ K) as [e [G U]].
 - unfold WbRobGroup.normal. rewrite (Capture.capture _ _ _ G U _ _ _ X),
   (Capture.capture _ _ _ G U _ _ _ Y). exact P.
 - rewrite (Capture.capture _ _ _ G U _ _ _ X). exact A.
Qed.
Theorem cleared init env s k n t m j :
 DutTrace.legal init env s k -> WbRobGeneration.origin env s k n t m ->
 ordinary s t m -> main s t m -> (S(S t)<=j<k)%nat ->
 WbRobTransition.clears s j n -> forall p,(j<p<=k)%nat -> RobIndex.phy_pending (fst(s p)) n=0.
Proof.
 intros L O P A J [_ D] p B.
 destruct (CsrPathCompletion.seed _ _ _ _ _ _ _ L O) as [T W].
 rewrite (one _ _ _ _ _ _ _ L T P A) in W.
 pose proof (proj1 (proj2 (WbRobGeneration.held _ _ _ _ _ _ O))) as N.
 pose proof (proj2 (proj2 (proj1 O))) as U.
 pose proof (prefix _ _ _ _ p L ltac:(lia)) as Y.
 refine (CsrPathPendingBit.finished _ _ _ _ _ _ Y N ltac:(exact (Nat.le_trans _ j _ (proj1 J) (Nat.lt_le_incl _ _ (proj1 B)))) _ W _).
 - intros i I. apply U. lia.
 - exact (CsrPathPendingBit.stable _ _ _ _ (S j) n 0 Y N (proj1 B) (fun i I=>U i ltac:(lia)) D).
Qed.
End CsrPathPendingFinal.
