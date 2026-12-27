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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
From Huma Require Import HumaDutStqHistory HumaDutStoreBus HumaDutStoreDecode
 HumaDutStoreDecodeData HumaDutLoadAddress.
From Huma Require Import HumaDutStqCommit HumaDutStqGates0 HumaDutStqGates1
  HumaDutStqEffects HumaDutLoadHistory HumaDutLoadFetch HumaDutLoadDecode
  HumaDutNpc HumaDutNpcRob HumaDutEdgeRetire.
Import StqTrace StqCommit StqHistory StqWrite.
From Huma Require Import HumaDutStqProtocol HumaDutReadRoute.
Import StqProtocol LoadLogic.
From Huma Require Import HumaDutSqWbd HumaDutSqCursor.
Import SqWbd SqCursor.
From Huma Require Import HumaDutSqGates.
Import SqGates.
From Huma Require Import HumaDutSqPrefix HumaDutCsrIrq HumaDutLdEnable HumaDutRobFlags.
From Huma Require Import HumaDutSqFlush HumaDutUpstream.
From Huma Require Import HumaDutDest HumaDutReclaim.
Import StqUpdate.
From Huma Require Import HumaDutSqNextEntries.
Import SqNextEntries.
From Huma Require Import HumaDutSqNextCert HumaDutSqNextAlloc.
Import SqNextCert SqNextAlloc.
From Huma Require Import HumaDutSqNextValid HumaDutSqNextFields HumaDutRetire.
Import SqNextValid.
From Huma Require Import HumaDutSqNormal HumaDutNoWrite HumaDutLdStep HumaDutRdStep HumaDutChecker
  HumaDutRead HumaDutReadLanes HumaDutReadZero HumaDutRetire HumaDutFetchLine HumaDutLdTrace HumaDutCapture0.
From Huma Require Import HumaDutMemStep HumaDutStqDataHistory HumaDutStqDataBridge.
From Huma Require Import HumaDutStqDataMem HumaDutSqNextPermit.
From Huma Require Import HumaDutSqNextMem HumaDutStqDataIssue HumaDutStqDataExecute.
From Huma Require Import HumaDutStqDataFinal.
From Huma Require Import HumaDutSqNextUpdate HumaDutSqNextDispatch HumaDutPriority HumaDutRobDonePhysical.
Import SqNextUpdate SqNextDispatch.
From Huma Require Import HumaDutSqNextReplay HumaDutSqNextWaveCert HumaDutSqNextWaves
 HumaDutSqNextMonitors HumaDutSqNextSignals HumaDutSqNextCollision.
From Huma Require Import HumaDutSqNextGeneration.
Import SqNextGeneration SqNextSignals.
From Huma Require Import HumaDutExLoadMux HumaDutExLoadArray HumaDutExLoadMeta
 HumaDutExLoadObserver HumaDutExLoadPort HumaDutExLoadQueue HumaDutExLoadResponse
 HumaDutExLoadFinal HumaDutReadZero HumaDutPc.
Import SqNextSensors SqNextSignals.
From Huma Require Import HumaDutLdOwnerRead.
Import LdOwnerRead.
From Huma Require Import HumaDutLdOwnerPins.
Import LdOwnerPins.
From Huma Require Import HumaDutLdOwnerPaths HumaDutLdOwnerHistory HumaDutLdOwnerUpdate HumaDutStqDataReg.
Import LdOwnerPaths LdOwnerHistory LdOwnerUpdate.
From Huma Require Import HumaDutMatchPath.
From Huma Require Import HumaDutLdOwnerMux.
Import LdOwnerMux.
From Huma Require Import HumaDutLdOwnerEnable HumaDutLdOwnerWinner.
From Huma Require Import HumaDutLdOwnerMatrix.
Import LdOwnerMatrix.
From Huma Require Import HumaDutLdOwnerClass.
Import LdOwnerClass.
From Huma Require Import HumaDutLdOwnerMatrixRead HumaDutMatchDispatch HumaDutRobDoneDispatch.
Import LdOwnerMatrixRead.
From Huma Require Import HumaDutLdOwnerOrigin HumaDutSqNextOwnership.
Import LdOwnerOrigin SqNextOwnership.
Module LdOwnerJoined.
(* At the last LDQ allocation, its destination port must receive a unique
   dispatch lane and the corresponding ROB write. No intervening reset or
   re-use of this ROB entry may separate that allocation and the report. *)
Definition same_dispatch st b l p :=
 forall u, (u<8)%nat -> linked p u -> RobDispatch.index st u = Z.of_nat (8*l+b) ->
 SqNextUpdate.fire st (SqNextAlloc.route b l) = true /\
 SqNextDispatch.packet_kind st b = kind_at st u.
Definition aligned (snapshots:nat -> IFF) j q b l :=
 exists k, latest snapshots j q = Some k /\ retained snapshots b l (S k) j /\
 let early := fst (snapshots k) in
 forall i, 0<=i<8 -> selected early i lanes <> [] ->
 identity (fst (snapshots j)) q = pair (vector early i lanes) ->
 exists p, selected early i lanes = [p] /\ same_dispatch early b l p.
Definition agreement (snapshots:nat->IFF) j b l :=
 let st := fst (snapshots j) in
 running st = true -> fire st (SqNextAlloc.route b l) = false ->
 forall r, In r ports -> violator st r = true -> rob_tag st r = Z.of_nat (8*l+b) ->
 forall q, 0<=q<64 -> observed_second st q = true -> observed_vio st q = true ->
 LdOwnerRead.index st q = rob_tag st r -> aligned snapshots j q b l.
Lemma preserve_kind start0 env snapshots a j b l :
 DutTrace.legal start0 env snapshots j -> (a<=j)%nat -> (b<8)%nat -> (l<16)%nat ->
 retained snapshots b l a j ->
 owner (fst (snapshots j)) b l = owner (fst (snapshots a)) b l.
Proof.
 induction j as [|j IH];intros D A B L K.
 - now replace a with O by lia.
 - destruct (Nat.eq_dec a (S j));[now subst|].
   pose proof (K j ltac:(lia)) as F. unfold keep in F. apply andb_true_iff in F as [R Y].
   apply negb_true_iff in Y.
   rewrite <- (IH (DutEdge.previous _ _ _ _ D) ltac:(lia) B L ltac:(intros t T;apply K;lia)).
   unfold owner. rewrite (proj1 (SqNextUpdate.on_trace _ _ _ _ b l D B L)).
   unfold next. now rewrite R,Y,Zmod_mod.
Qed.
Theorem no_store start0 env snapshots j q b l :
 DutTrace.legal start0 env snapshots j -> (b<8)%nat -> (l<16)%nat -> 0<=q<64 ->
 LdOwnerRead.index (fst (snapshots j)) q = Z.of_nat (8*l+b) ->
 aligned snapshots j q b l -> owner (fst (snapshots j)) b l <> 6.
Proof.
 intros D B L Q A [k [W [T M]]].
 destruct (LdOwnerOrigin.recent _ _ _ _ _ _ D Q W) as [i [I [N [V Y]]]].
 destruct (M i I N Y) as [p [P R]].
 rewrite P in V. inversion V as [|? ? [u [U [K [C J]]]] _];subst.
 unfold vector in Y. rewrite P in Y. cbn [map fold_right] in Y. rewrite Z.lor_0_r,J in Y.
 assert (G:RobDispatch.index (fst (snapshots k)) u = Z.of_nat (8*l+b)).
 { exact (eq_trans (f_equal fst (eq_sym Y)) A). }
 destruct (R u U K G) as [F X].
 destruct (proj1 (most_recent _ _ _ _) W) as [E _].
 rewrite (preserve_kind _ _ _ _ _ _ _ D E B L T).
 pose proof (MatchPath.earlier _ _ _ _ (S k) D E) as D0.
 destruct (running (fst (snapshots k))) eqn:O.
 - unfold owner. rewrite (proj1 (SqNextDispatch.allocated _ _ _ _ b l D0 B L O F)),X.
   destruct C as [-> | ->];discriminate.
 - unfold owner. rewrite (proj1 (SqNextUpdate.on_trace _ _ _ _ b l D0 B L)).
   unfold next. rewrite O. discriminate.
Qed.
Theorem refine start0 env snapshots j b l :
 DutTrace.legal start0 env snapshots j -> (b<8)%nat -> (l<16)%nat ->
 agreement snapshots j b l -> local_owner (fst (snapshots j)) b l.
Proof.
 intros D B L M R F r I V T.
 destruct (LdOwnerHistory.violator_origin _ _ _ _ _ D I V) as [q [Q [X [Y [E _]]]]].
 rewrite <- (reconstructed _ _ _ _ _ D Q) in E.
 exact (no_store _ _ _ _ _ _ _ D B L Q (eq_trans (eq_sym E) T)
   (M R F r I V T q Q X Y (eq_sym E))).
Qed.
Theorem clear start0 env snapshots j i :
 DutTrace.legal start0 env snapshots (S j) ->
 let st := fst (snapshots j) in Priority.event (env j) (env (S j)) st i ->
 Npc.ty st i = 6 ->
 let a := RobPhysical.index st i in
 (forall k, (k<j)%nat -> agreement snapshots k (a mod 8) (a/8)) ->
 RobFlags.on st i 5 = false.
Proof.
 intros D st E Y a O. apply (store_clear _ _ _ _ _ D E Y).
 intros k K. pose proof (RobPhysical.event _ _ _ _ _ D E) as [_ [_ [_ A]]].
 assert (N:(a<128)%nat) by (exact (proj1 (A i ltac:(lia)))).
 refine (refine _ _ _ _ _ _ (MatchPath.earlier _ _ _ _ k D ltac:(lia)) _ _ (O k K)).
 - apply Nat.mod_upper_bound;lia.
 - apply Nat.div_lt_upper_bound;[lia|exact N].
Qed.
End LdOwnerJoined.
