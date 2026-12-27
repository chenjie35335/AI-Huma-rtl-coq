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
From Huma Require Import HumaDutLdOwnerHistory.
From Huma Require Import HumaDutExLoadAgPins.
Import ExLoadAgPins.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.
Module ExLoadAgUpdate.
Definition accepted st q := flag_of st (accept (route q)).
Definition f3 st q := grab st (ag (route q)) 8 3.
Definition stored st q := word st (ff q 4) mod 8.
Definition old_bits st t :=
 parts (word st (id (dest t)))
 (parts (parts (word st (id (func t))) (word st (id (va t))) 3 32)
        (parts (word st (id (pav t))) (word st (id (pa t))) 1 32) 35 33) 7 68.
Definition ag_bits st t :=
 parts (grab st (ag t) 8 10) (parts (grab st (ag t) 18 32) 0 32 33) 10 65.
Definition merged_bits st t :=
 parts (parts (grab st (gate t) 33 42) (word st (id (extra t))) 42 34)
  (parts (parts (word st (id (misc t))) (word st (id (lr t))) 1 1)
         (parts (word st (id (result_d t))) (word st (id (snap t))) 32 7) 2 39) 76 41.
Lemma nested x : cut (cut x 33 42) 32 3 = cut x 65 3.
Proof.
 unfold cut,bitSlice. rewrite Z.shiftr_land,Z.shiftr_shiftr by lia.
 change (Z.land (Z.land (Z.shiftr x 65) 1023) 7 = Z.land (Z.shiftr x 65) 7).
 rewrite <- Z.land_assoc. reflexivity.
Qed.
Lemma nested_ag x : cut (cut x 8 10) 0 3 = cut x 8 3.
Proof.
 unfold cut,bitSlice. rewrite Z.shiftr_land,Z.shiftr_shiftr by lia.
 change (Z.land (Z.land (Z.shiftr x 8) 1023) 7 = Z.land (Z.shiftr x 8) 7).
 rewrite <- Z.land_assoc. reflexivity.
Qed.
Lemma merged_field st t : cut (merged_bits st t) 107 3 = cut (word st (id (gate t))) 65 3.
Proof.
 unfold merged_bits. rewrite cut_split by lia.
 change (cut (parts (grab st (gate t) 33 42) (word st (id (extra t))) 42 34) 66 3 = cut (word st (id (gate t))) 65 3).
 rewrite cut_split by lia. apply nested.
Qed.
Lemma ag_field st t : cut (ag_bits st t) 65 3 = grab st (ag t) 8 3.
Proof. unfold ag_bits. rewrite cut_split by lia. apply nested_ag. Qed.
Lemma old_field st t : cut (old_bits st t) 65 3 = word st (id (func t)) mod 8.
Proof.
 unfold old_bits. repeat (rewrite cut_split by lia;
      cbv [Z.ltb Z.compare Pos.compare Pos.compare_cont Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double]).
 rewrite cut_zero by lia. reflexivity.
Qed.
Lemma gate_field start env snapshots j q :
 DutTrace.legal start env snapshots j -> 0<=q<64 ->
 let st := fst (snapshots j) in let t := route q in
 allocated st q = false ->
 cut (word st (id (gate t))) 65 3 = if accepted st q then f3 st q else stored st q.
Proof.
 intros L B st t F. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [X D]]].
 pose proof (input_ok _ B) as I. unfold input_test in I. fold t in I.
 destruct (D _ _ _ I) as [v [R E]].
 assert (N:good d st 75 (ref (unused t)) v).
 { exact (conj R (eq_trans (X _ _ _ I) E)). }
 destruct (LdOwnerPins.valid _ B) as [A _].
 pose proof (ExLoadAgPins.valid _ B) as T. unfold test in T. fold t in T.
 destruct T as (K & Ag & Dt & V & Pv & P & Fn & _ & _ & _ & _ & _ & _ & _ & J & M & G & _).
 assert (U:good d st 75 (ref (accept_d t)) (if accepted st q then ag_bits st t else old_bits st t)).
 { refine (mux _ _ H _ _ _ _ _ _ _ _ _ _ M ltac:(lia) (StqWrite.flagbit _ _ H _ K) _ _).
   - apply (LoadAddress.combine _ _ 10 65);try lia.
     + apply (fragment _ _ H);try lia;exact Ag.
     + apply (LoadAddress.combine _ _ 32 33);try lia.
       * apply (fragment _ _ H);try lia;exact Ag.
       * split;[lia|reflexivity].
   - apply (LoadAddress.combine _ _ 7 68);try lia.
     + apply (StqWrite.full _ _ H);try lia;assumption.
     + apply (LoadAddress.combine _ _ 35 33);try lia.
       * apply (LoadAddress.combine _ _ 3 32);try lia;apply (StqWrite.full _ _ H);try lia;assumption.
       * apply (LoadAddress.combine _ _ 1 32);try lia;apply (StqWrite.full _ _ H);try lia;assumption. }
 pose proof (Stq.result _ _ H _ _ _ _ G (proj2 (mux _ _ H _ _ _ _ _ _ _ _ _ _ G
    ltac:(lia) (StqWrite.flagbit _ _ H _ A) N U))) as Z.
 unfold allocated in F. unfold st in F |- *. rewrite Z,F. destruct (accepted _ _).
 - apply ag_field.
 - rewrite old_field,J. reflexivity.
Qed.
Theorem on_trace start env snapshots j q :
 DutTrace.legal start env snapshots (S j) -> 0<=q<64 ->
 let st := fst (snapshots j) in let after := fst (snapshots (S j)) in
 word after (ff q 4) = if allocated st q then 0 else if accepted st q then f3 st q else stored st q.
Proof.
 intros L B st after. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (LdOwnerPins.valid _ B) as [A _].
 pose proof (ExLoadAgPins.valid _ B) as T. unfold test in T. set (t:=route q) in *.
 destruct T as (_ & _ & _ & _ & _ & _ & _ & X & M & R & D & S & G & C & J & _ & _ & Y & Z).
 assert (W : good d st 117 (ref (all_d t)) (if allocated st q then 0 else merged_bits st t)).
 { refine (mux _ _ H _ _ _ _ _ _ _ _ _ _ Y ltac:(lia) (StqWrite.flagbit _ _ H _ A) _ _).
   - split;[lia|reflexivity].
   - apply (LoadAddress.combine _ _ 76 41);try lia.
     + apply (LoadAddress.combine _ _ 42 34);try lia.
       * apply (fragment _ _ H);try lia;assumption.
       * apply (StqWrite.full _ _ H);try lia;assumption.
     + apply (LoadAddress.combine _ _ 2 39);try lia.
       * apply (LoadAddress.combine _ _ 1 1);try lia;apply (StqWrite.full _ _ H);try lia;assumption.
       * apply (LoadAddress.combine _ _ 32 7);try lia;apply (StqWrite.full _ _ H);try lia;assumption. }
 pose proof (Stq.result _ _ H _ _ _ _ Y (proj2 W)) as E.
 destruct (fragment d st H _ 117 107 3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) C) as [N V].
 pose proof (U _ _ _ Z eq_refl eq_refl _ (resize_same d st 3 _ _ ltac:(lia) N V)) as P.
 cbn [RV.lhs] in P. fold after st in P. rewrite <- J. unfold word at 1. rewrite P.
 change (grab st (all_d t) 107 3 = if allocated st q then 0 else if accepted st q then f3 st q else stored st q). unfold grab. fold st in E. rewrite E.
 destruct (allocated st q) eqn:F;[reflexivity|]. rewrite merged_field.
 exact (gate_field _ _ _ _ _ (DutEdge.previous _ _ _ _ L) B F).
Qed.
End ExLoadAgUpdate.
