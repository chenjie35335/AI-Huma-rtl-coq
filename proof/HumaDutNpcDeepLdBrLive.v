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
Module NpcDeepLdBrLive.
Import NpcDeepLdState LdOwnerUpdate LdOwnerHistory WbRobRetained NpcDeepLdWindow.
Theorem previous_generation init env s j q m n :
 DutTrace.legal init env s j -> (0<m<j)%nat -> 0<=q<64 ->
 active s m q -> present s q m=true -> LdOwnerRead.index (fst(s m)) q=Z.of_nat n ->
 exists k, span s q m k /\ RobRecover.live (fst(s m)) n /\ unallocated s (S k) (S m) n.
Proof.
 intros L M Q O B T. pose proof (prefix _ _ _ _ m L ltac:(lia)) as P.
 destruct (history _ _ _ _ _ P ltac:(lia) Q ltac:(intros;apply O;lia) B) as [k W].
 destruct (allocation _ _ _ _ _ _ _ P Q W T) as [N A].
 exists k. split;[exact W|].
 pose proof W as (K&F&Y&C).
 assert (D:forall t,(k<=t<m)%nat -> present s q (S t)=true).
 { intros t J. destruct (Nat.eq_dec t k) as [->|R];[exact F|apply C;lia]. }
 pose proof (proj1 (powered _ _ _ _ _ (prefix _ _ _ _ (S k) L ltac:(lia)) Q F)) as K0.
 apply (NpcDeepLifeWindow.segment _ _ _ _ _ _ (prefix _ _ _ _ (S m) L ltac:(lia)) K N A).
 - intros t J. split.
   + exact (proj2 (powered _ _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia)) Q (D t J))).
   + exact (proj1 (proj2 (O t ltac:(lia))) (D t J)).
 - intros t J. pose proof (proj2 (proj2 (O t ltac:(lia))) (D t ltac:(lia)) (proj2 (C t J))) as X.
   pose proof (f_equal (@fst Z Z) (older _ _ _ _ _ _ t P Q W ltac:(lia))) as G.
   change (LdOwnerRead.index (fst(s t)) q=LdOwnerRead.index (fst(s m)) q) in G.
   rewrite G,T,Nat2Z.id in X. exact X.
Qed.

Theorem carry init env s q k m b i: DutTrace.legal init env s m -> 0<=q<64 -> 0<=b<32 ->
 (i<8)%nat -> span s q m k ->
 NpcDeepLdCut.packet (fst(s k)) q=StqFastTypeQBOr.code (fst(s k)) i ->
 StqFastTypeQBTrace.tagged s m b k i -> Z.testbit (NpcDeepLdCut.bits (fst(s m)) q) b=true.
Proof.
 intros L Q B I [K [F [W X]]] P [A C].
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ k L ltac:(lia))) as [d H].
 assert (R:Z.testbit (NpcDeepLdCut.bits (fst(s(S k))) q) b=true).
 { rewrite (NpcDeepLdCut.step _ _ _ _ _ (prefix _ _ _ _ (S k) L ltac:(lia)) Q).
   unfold pushed in W. rewrite W,P,(StqFastTypeQBDispatch.chosen d _ H _ _ I B),A,C by lia. reflexivity. }
 enough (D:forall t,(k<t<=m)%nat -> Z.testbit (NpcDeepLdCut.bits (fst(s t)) q) b=true) by (apply D;lia).
 intros t. induction t as [|t IH];[lia|]. intro T.
 destruct (Nat.eq_dec t k) as [->|E];[exact R|].
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ t L ltac:(lia))) as [e V].
 pose proof (proj2 (X t ltac:(lia))) as U. unfold pushed in U.
 rewrite (NpcDeepLdCut.step _ _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia)) Q),U,
   (NpcDeepLdCut.filtered _ _ V _ _ Q B (C t ltac:(lia))). apply IH;lia.
Qed.
Theorem recover init env s q t:
 DutTrace.legal init env s (S t) -> (0<t)%nat -> 0<=q<64 -> RobHistory.redirects env s (S t) ->
 StqFastTypeQBGrantAt.issue env s t -> active s t q ->
 present s q t=true -> present s q (S t)=true -> pushed s q t=false ->
 NpcDeepLifeWait.survives (fst(s t)) (Z.to_nat (LdOwnerRead.index (fst(s t)) q)).
Proof.
 intros L T Q D G O B C Y. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H]. set (n:=Z.to_nat (LdOwnerRead.index (fst(s t)) q)).
 assert (R:LdOwnerRead.index (fst(s t)) q=Z.of_nat n).
 { unfold n. rewrite Z2Nat.id;[reflexivity|]. unfold LdOwnerRead.index. apply Z.mod_pos_bound;lia. }
 destruct (previous_generation _ _ _ _ q t n L ltac:(lia) Q O B R) as (k&W&V&U).
 destruct (NpcDeepLdBrPush.origin_of _ _ _ _ _ _ _ P Q (recent _ _ _ _ W) R) as [i [A X]].
 refine (NpcDeepMaskBase.retain _ _ n _ H _ (NpcDeepLdCut.clear _ _ _ _ _ L Q B Y C)).
 intros F x Z0.
 pose proof (proj1 (powered _ _ _ _ _ (prefix _ _ _ _ (S k) L ltac:(pose proof (proj1 W);lia)) Q (proj1 (proj2 W)))) as K.
 pose proof (proj1 (NpcDeepLdState.step _ _ _ _ _ L Q C)) as J.
 pose proof (NpcDeepTagMarked.marked _ _ _ _ _ _ _ L D G J (conj K (proj1 W)) A
  ltac:(intros p E;apply U;lia) F x Z0) as M.
 exact (carry _ _ _ _ _ _ _ _ P Q (proj1 (PhysicalPc.get d _ H 236989 5 849 1017 ltac:(vm_compute;auto)))
   (proj1 (proj1 A)) W X M).
Qed.
End NpcDeepLdBrLive.
