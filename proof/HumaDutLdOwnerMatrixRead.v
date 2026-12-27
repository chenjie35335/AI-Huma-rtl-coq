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
Module LdOwnerMatrixRead.
Definition code st r := parts (parts (word st (id (slot r))) (grab st (rid r) 0 7) 6 7)
 (parts (word st (id (ebit r))) (word st (id (mdp r))) 1 6) 13 7.
Definition selected st i (ps:list (decoder*src)) := filter (fun p => choice st i (fst p)) ps.
Definition vector st i ps := fold_right Z.lor 0 (map (fun p => code st (snd p)) (selected st i ps)).
Definition legal (p:decoder*src) := exists o,0<=o<8 /\ layout (fst p) o.
Lemma legal_inputs : Forall legal lanes.
Proof.
 assert (L:Forall (fun x => 0<=x<8) indices) by (repeat constructor;discriminate).
 pose proof LdOwnerMatrix.checked as V. unfold lanes. generalize fields.
 induction V as [|p i ps os D U IH];intros [|a tl];try constructor;inversion L;subst;[exists i;split;assumption|apply IH;assumption].
Qed.
Definition quiet d st xs :=
 Forall (fun p => ev d st (ref (gate (fst p))) = value 1 0) (map adapter xs).
Section Frame.
Variables d st:State.
Hypothesis H : observed d st.
Local Notation G := (good d st).
Local Notation B := (PhysicalGuard.read d st).
Lemma payload r : record_valid r -> G 20 (encode r) (code st r).
Proof.
 intros [X [Y [U V]]]. unfold encode,code. apply (LoadAddress.combine d st 13 7);try lia.
 - apply (LoadAddress.combine d st 6 7);try lia.
   + apply (StqWrite.full d st H);[lia|exact X].
   + apply (fragment d st H);try lia;exact Y.
 - apply (LoadAddress.combine d st 1 6);try lia;apply (StqWrite.full d st H);try lia;assumption.
Qed.
Lemma masked x r b : B (id (go x)) b ->
 record_valid r -> drives (data x) 20 (VExprBinOp VBinBAnd (encode r) (fill x)) ->
 G 20 (ref (data x)) (if b then code st r else 0).
Proof.
 intros Y V R. destruct (payload _ V) as [C T].
 assert (M:ev d st (fill x) = value 20 (if b then Z.ones 20 else 0)).
 { unfold ev,fill,ref,node,join,RV.cast. cbn [evalExpr].
   unfold PhysicalGuard.read in Y. rewrite Y. destruct b;reflexivity. }
 split;[destruct b;lia|]. apply (compute _ _ H _ _ _ _ _ _ R).
 apply Pack.resize_same;[lia|destruct b;lia|].
 unfold ev in T,M |- *. cbn [evalExpr]. rewrite T,M. destruct b.
 - change (value 20 (Z.land ((code st r mod 2^20) mod 2^20) (Z.ones 20)) = value 20 (code st r)).
   rewrite Z.land_ones by lia. now rewrite !Zmod_mod,(Z.mod_small _ _ C).
 - change (value 20 (Z.land ((code st r mod 2^20) mod 2^20) 0) = value 20 0).
   now rewrite Z.land_0_r.
Qed.
Lemma merged p a b x y :
 drives p 20 (VExprBinOp VBinBOr a b) -> G 20 a x -> G 20 b y -> G 20 (ref p) (Z.lor x y).
Proof.
 intros R [X A] [Y C].
 assert (P:0<=Z.lor x y<2^20).
 { apply (HumaStoreChecker.bitwise_bounded Z.lor orb _ _ _ Z.lor_spec eq_refl); auto;lia. }
 split;[exact P|]. apply (compute _ _ H _ _ _ _ _ _ R). apply Pack.resize_same;[lia|exact P|].
 unfold ev in A,C |- *. cbn [evalExpr]. rewrite A,C.
 change (value 20 (Z.lor ((x mod 2^20) mod 2^20) ((y mod 2^20) mod 2^20)) =
   value 20 (Z.lor x y)).
 now rewrite !Zmod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y).
Qed.
Lemma evaluate i x xs ps : 0<=i<8 -> chain i (x::xs) ps -> Forall legal ps ->
 G 20 (ref (union x)) (vector st i ps) /\ (selected st i ps = [] -> quiet d st (x::xs)).
Proof.
 intros I. revert x xs. induction ps as [|[p r] ps IH];intros x xs T L;[destruct xs;contradiction|].
 inversion L as [|? ? [o [O K]] M];subst.
 assert (W:stage x i (p,r)).
 { destruct xs,ps;cbn [chain] in T;tauto. }
 assert (U:at_pin (mask p) 8).
 { destruct K as (_&_&_&_&_&_&_&_&_&_&_&_&_&_&D). unfold at_pin,Frame.located. unfold drives in D.
   cbn [fst] in D. rewrite D;split;reflexivity. }
 pose proof (decision d st H x i p r (proj1 K) U I W) as E.
 pose proof (masked x r _ E (proj1 W) (proj2 (proj2 W))) as V.
 change (selected st i ((p,r)::ps)) with
   (if choice st i p then (p,r)::selected st i ps else selected st i ps).
 unfold vector. cbn [selected filter fst].
 destruct xs as [|y ys].
 - destruct ps;[|contradiction]. cbn [chain] in T. rewrite (proj2 T).
   destruct (choice st i p);cbn [map fold_right snd filter selected].
   + rewrite Z.lor_0_r. split;[exact V|discriminate].
   + split;[exact V|]. intro. constructor;[exact E|constructor].
 - destruct T as [_ [J K0]]. destruct (IH _ _ K0 M) as [A C].
   pose proof (merged _ _ _ _ _ J A V) as D.
   destruct (choice st i p);cbn [map fold_right snd].
   + rewrite Z.lor_comm. split;[exact D|discriminate].
   + rewrite Z.lor_0_r in D. split;[exact D|]. intro R. constructor;[exact E|exact (C R)].
Qed.
End Frame.
End LdOwnerMatrixRead.
