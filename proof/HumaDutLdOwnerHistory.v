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
From Huma Require Import HumaDutLdOwnerUpdate HumaDutSqNextOwnership.
Import LdOwnerUpdate.
Module LdOwnerHistory.
(* The LDQ tag/epoch pair has no reset assignment. Preserve the initial
   physical value until the first allocation to this slot. *)
Definition identity st q := (index st q, owner_flag st q).
Definition dispatched st q :=
 let p := incoming st q in (cut p 1 7 mod 128,cut p 0 1 mod 2).
Fixpoint latest (snapshots:nat->IFF) j q :=
 match j with
 | O => None
 | S k => if allocated (fst (snapshots k)) q then Some k else latest snapshots k q
 end.
Definition provenance (snapshots:nat->IFF) j q :=
 match latest snapshots j q with
 | Some k => dispatched (fst (snapshots k)) q
 | None => identity (fst (snapshots O)) q
 end.
Lemma most_recent snapshots j q k : latest snapshots j q = Some k <->
 (k<j)%nat /\ allocated (fst (snapshots k)) q = true /\
 forall m,(k<m<j)%nat -> allocated (fst (snapshots m)) q = false.
Proof.
 induction j;[split;[discriminate|intros [F _];lia]|]. cbn [latest].
 destruct (allocated (fst (snapshots j)) q) eqn:F.
 - split.
   + intro E. inversion E;subst. split;[lia|]. split;[exact F|intros;lia].
   + intros [I [_ A]]. destruct (Nat.eq_dec k j);[now subst|].
     specialize (A j ltac:(lia)). congruence.
 - rewrite IHj. split;intros [I [T A]].
   + split;[lia|]. split;[exact T|]. intros m M.
     destruct (Nat.eq_dec m j);[now subst|apply A;lia].
   + split;[destruct (Nat.eq_dec k j);[subst;congruence|lia]|].
     split;[exact T|intros;apply A;lia].
Qed.
Theorem reconstructed start0 env snapshots j q :
 DutTrace.legal start0 env snapshots j -> 0<=q<64 ->
 identity (fst (snapshots j)) q = provenance snapshots j q.
Proof.
 induction j as [|j IH];intros L B;[reflexivity|].
 destruct (LdOwnerUpdate.on_trace _ _ _ _ _ L B) as [A C].
 unfold identity,index,owner_flag. rewrite A,C. unfold provenance. cbn [latest].
 destruct (allocated _ _);[reflexivity|].
 unfold index,owner_flag. rewrite !Zmod_mod. exact (IH (DutEdge.previous _ _ _ _ L) B).
Qed.
Theorem violator_origin start0 env snapshots j r :
 DutTrace.legal start0 env snapshots j -> In r ports ->
 let st := fst (snapshots j) in violator st r = true ->
 exists q, 0<=q<64 /\ observed_second st q = true /\ observed_vio st q = true /\
 rob_tag st r = fst (provenance snapshots j q) /\
 owner_flag st q = snd (provenance snapshots j q).
Proof.
 intros L M st V. destruct (LdOwnerRead.on_trace _ _ _ _ _ L M) as [q [B [A [S W]]]].
 exists q. rewrite <- (reconstructed _ _ _ _ _ L B). unfold violator in V.
 rewrite !andb_true_iff in V. destruct V as [[[_ _] X] Y]. unfold st in X,Y.
 unfold st. rewrite <- S,<- W. exact (conj B (conj X (conj Y (conj A eq_refl)))).
Qed.
Definition source_ok (snapshots:nat->IFF) j b l :=
 let st := fst (snapshots j) in
 running st = true -> fire st (SqNextAlloc.route b l) = false ->
 forall r, In r ports -> violator st r = true ->
 forall q, 0<=q<64 -> observed_second st q = true -> observed_vio st q = true ->
 rob_tag st r = fst (provenance snapshots j q) ->
 fst (provenance snapshots j q) = Z.of_nat (8*l+b) -> SqNextOwnership.owner st b l <> 6.
Theorem refine start0 env snapshots j b l :
 DutTrace.legal start0 env snapshots j ->
 (source_ok snapshots j b l <-> SqNextOwnership.local_owner (fst (snapshots j)) b l).
Proof.
 intros L. split.
 - intros T R F r M V E. destruct (violator_origin _ _ _ _ _ L M V) as [q [B [S [W [X _]]]]].
   exact (T R F r M V q B S W X (eq_trans (eq_sym X) E)).
 - intros T R F r M V q B S W X E. exact (T R F r M V (eq_trans X E)).
Qed.
End LdOwnerHistory.
