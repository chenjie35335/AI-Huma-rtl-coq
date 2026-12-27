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
Module SqNextOwnership.
Definition owner st b l := word st (start b l+15) mod 32.
(* A one-cycle obligation on the four load writeback ports. Only ports
   that report violations and target retained entries need ownership. *)
Definition local_owner st b l :=
 running st = true -> fire st (route b l) = false ->
 forall r, In r SqNextSensors.ports -> violator st r = true ->
 rob_tag st r = Z.of_nat (8*l+b) -> owner st b l <> 6.
Definition safe st b l := owner st b l = 6 -> flag st (start b l+7) = false.
Lemma preserve start0 env snapshots j b l :
 DutTrace.legal start0 env snapshots (S j) -> (b<8)%nat -> (l<16)%nat ->
 let st := fst (snapshots j) in let after := fst (snapshots (S j)) in
 safe st b l -> local_owner st b l -> safe after b l.
Proof.
 intros L B I st after S O. unfold safe,owner,flag. intro K.
 destruct (SqNextUpdate.on_trace _ _ _ _ b l L B I) as [X [Y _]].
 fold st after in X,Y. rewrite X in K. rewrite Y.
 unfold next in K |- *. destruct (running st) eqn:R;[|reflexivity].
 destruct (fire st (route b l)) eqn:F.
 - destruct (allocated _ _ _ _ _ _ L B I R F) as [_ C].
   unfold next in Y. rewrite R,F in Y. rewrite <- Y. exact (f_equal (fun x => x =? 1) C).
 - rewrite Zmod_mod in K.
   assert (T:collision st (8*l+b) = false).
   { apply miss. intros r M V E. exact (O R F r M V E K). }
   destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
   rewrite (SqNextCollision.replayed d st b l H B I),T,(S K). reflexivity.
Qed.
Lemma always_safe start0 env snapshots j b l :
 DutTrace.legal start0 env snapshots j -> (b<8)%nat -> (l<16)%nat -> (0<j)%nat ->
 (forall k,(k<j)%nat -> local_owner (fst (snapshots k)) b l) ->
 safe (fst (snapshots j)) b l.
Proof.
 induction j as [|j IH];intros L B I J T;[lia|].
 pose proof (DutEdge.previous _ _ _ _ L) as P. destruct j as [|j].
 - intro K. destruct (SqNextUpdate.on_trace _ _ _ _ b l L B I) as [_ [A _]].
   unfold flag. rewrite A. unfold next. rewrite (reset0 _ _ _ P). reflexivity.
 - exact (preserve _ _ _ _ _ _ L B I (IH P B I ltac:(lia) (fun k K => T k ltac:(lia)))
     (T (S j) ltac:(lia))).
Qed.
Definition owns (snapshots:nat -> IFF) j i :=
 let a := RobPhysical.index (fst (snapshots j)) i in
 forall k,(k<j)%nat -> local_owner (fst (snapshots k)) (a mod 8) (a/8).
Theorem store_clear start0 env snapshots j i :
 DutTrace.legal start0 env snapshots (S j) ->
 let st := fst (snapshots j) in Priority.event (env j) (env (S j)) st i ->
 Npc.ty st i = 6 -> owns snapshots j i -> RobFlags.on st i 5 = false.
Proof.
 intros L st E K T. destruct (SqNextReplay.event _ _ _ _ _ L E) as [X [_ F]].
 destruct (RobPhysical.event _ _ _ _ _ L E) as [_ [_ [_ P]]].
 set (a := RobPhysical.index (fst (snapshots j)) i).
 assert (A:(a<128)%nat) by (exact (proj1 (P i ltac:(lia)))).
 assert (B:(a mod 8<8)%nat) by (apply Nat.mod_upper_bound;lia).
 assert (I:(a/8<16)%nat) by (apply Nat.div_lt_upper_bound;[lia|exact A]).
 assert (J:(0<j)%nat).
 { destruct j;[|lia]. destruct E as [_ [R _]].
   destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & Z & _).
   discriminate (Retire.unique _ _ _ _ _ R Z). }
 pose proof (DutEdge.previous _ _ _ _ L) as D.
 unfold st in K |- *. rewrite X in K. rewrite F.
 change (SqNextReplay.selected snapshots j i) with (SqNextReplay.replay snapshots j (a mod 8) (a/8)) in K |- *.
 rewrite (SqNextReplay.history _ _ _ _ _ _ D B I) in K |- *.
 cbn [fst snd] in K |- *. apply (always_safe _ _ _ _ _ _ D B I J T).
 unfold owner. rewrite K. reflexivity.
Qed.
End SqNextOwnership.
