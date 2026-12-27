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
Module LdOwnerUpdate.
Definition allocated st q := flag_of st (alloc (route q)).
Definition incoming st q := grab st (payload (route q)) 39 8.
Definition combined st q :=
 if allocated st q then incoming st q else parts (word st (ff q 14)) (word st (ff q 13)) 7 1.
Section Run.
Variables d st after : State.
Hypothesis H : observed d st.
Hypothesis U : DutEdge.updates d st after.
Lemma update t p k o w x :
 0<w -> 0<=o -> o+w<=8 ->
 latch (row_at cells) t p k o w -> member (row_at cells) (merged t) 8 ->
 word st (id (merged t)) = x -> word after k = cut x o w.
Proof.
 intros W O B [_ [_ A]] T X.
 destruct (fragment d st H _ _ _ _ W O B ltac:(lia) T) as [N E].
 pose proof (resize_same d st _ _ _ W N E) as R.
 pose proof (U _ _ _ A eq_refl eq_refl _ R) as M.
 cbn [RV.lhs] in M. unfold word. rewrite M. unfold grab. now rewrite X.
Qed.
Lemma stack_value q : 0<=q<64 ->
 word st (id (merged (route q))) = combined st q.
Proof.
 intro B. destruct (valid _ B) as (A & P & _ & [X [M _]] & [Y [N _]] & R).
 pose proof (StqWrite.flagbit d st H _ A) as W.
 pose proof (fragment d st H _ 54 39 8 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) P) as L.
 pose proof (StqWrite.full d st H _ 7 ltac:(lia) M) as G.
 pose proof (StqWrite.full d st H _ 1 ltac:(lia) N) as K.
 rewrite X in G. rewrite Y in K.
 pose proof (LoadAddress.combine d st 7 1 _ _ _ _ ltac:(lia) ltac:(lia) G K) as C.
 exact (Stq.result _ _ H _ _ _ _ R (proj2 (mux d st H _ _ _ _ _ _ _ _ _ _ R ltac:(lia) W L C))).
Qed.
End Run.
Theorem on_trace start0 env snapshots j q :
 DutTrace.legal start0 env snapshots (S j) -> 0<=q<64 ->
 let st := fst (snapshots j) in let after := fst (snapshots (S j)) in
 word after (ff q 14) = (if allocated st q then cut (incoming st q) 1 7 else index st q) /\
 word after (ff q 13) = (if allocated st q then cut (incoming st q) 0 1 else owner_flag st q).
Proof.
 intros L B st after. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (valid _ B) as (_ & _ & M & A & C & _).
 pose proof (stack_value d st H q B) as X.
 rewrite (update d st after H U _ _ _ 1 7 _ ltac:(lia) ltac:(lia) ltac:(lia) A M X),
   (update d st after H U _ _ _ 0 1 _ ltac:(lia) ltac:(lia) ltac:(lia) C M X).
 unfold combined. destruct (allocated st q);[split;reflexivity|].
 split;rewrite cut_split by lia.
 - change (cut (word st (ff q 14)) 0 7 = index st q). rewrite cut_zero by lia. reflexivity.
 - change (cut (word st (ff q 13)) 0 1 = owner_flag st q). rewrite cut_zero by lia. reflexivity.
Qed.
End LdOwnerUpdate.
