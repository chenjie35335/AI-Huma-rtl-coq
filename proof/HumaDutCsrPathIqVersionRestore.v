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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutPc
 HumaDutStateNextRefine HumaDutStateNextOverwrite HumaDutStateNextCollision
 HumaDutArb HumaDutArbWriter HumaDutArbHistory HumaDutArbResults HumaDutArbReplay HumaDutPrfWriter.
From Huma Require Import HumaDutStateNextTimeline HumaDutStateNextVisible
 HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutWbRobOrigin HumaDutWbRobRetained
 HumaDutRobDonePhysical HumaDutRobDoneCursor HumaDutRobDonePort HumaDutMatchDispatch.
From Huma Require Import HumaDutStateNextOwner HumaDutStateNextProducer HumaDutWbRobEdge
  HumaDutWbRobAlloc HumaDutWbRobTagTrace HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutStateNextLocal HumaDutStateNextAge HumaDutStateNextInvariant
 HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite
 HumaDutWbRobEnqueue HumaDutWbRobOwned HumaDutWbRobDispatch HumaDutWbRobGeneration
 HumaDutWbRobHistory HumaDutWbRobOrdinary HumaDutRobDoneEnqueue HumaDutRobDoneRetention
 HumaDutRobDoneAllocation HumaDutRobDoneSurvivor HumaDutRobDoneHistory.
From Huma Require Import HumaDutStateNextFresh HumaDutStateNextInput HumaDutRobMask HumaDutExMulMask.
From Huma Require Import HumaDutStateNextGrant HumaDutWbRobMask.
From Huma Require Import HumaDutStateNextMuxTree HumaDutStateNextOnehot HumaDutStateNextMerge
 HumaDutStateNextMap HumaDutTrapLogic HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutStateNextPriority HumaDutStateNextChoose HumaDutMoveTree.
From Huma Require Import HumaDutSpecZero HumaDutSpecFlush HumaDutSpecTimeline HumaDutSpecCheckpoint
 HumaDutSpecAnchor HumaDutSpecMap HumaDutSpecLast HumaDutWbRobRetained.
From Huma Require Import HumaDutSpecBank0 HumaDutSpecChoose HumaDutSpecRegister HumaDutSpecRestore HumaDutSpecSnapshot HumaDutSpecClock HumaDutMoveSample HumaDutGprPermitPins HumaDutStateNextPriority.
Import StateNextMap MatchTree.
From Huma Require Import HumaDutSpecSavePins.
Import SpecSavePins.
From Huma Require Import HumaDutSpecSaveWires HumaDutSpecSavePort.
From Huma Require HumaStoreChecker.
From Huma Require Import HumaDutCsrPathFreeChoice.
From Huma Require Import HumaDutCsrPathFreePayload HumaDutCsrPathSnapEnable
 HumaDutCsrPathSnapBus HumaDutCsrPathOldMaintain HumaDutSpecSwitch.
From Huma Require Import HumaDutCsrPathIqVersionSnap HumaDutStqFastTypeQBDVersion.
Module CsrPathIqVersionRestore.
Import CsrPathFreeChoice CsrPathFreePayload.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma payload q j:(q<32)%nat -> (j<8)%nat -> selected st q j=true ->
 word st (id (SpecRegister.payload (SpecRegister.row q)))=contents st (bus j).
Proof.
 intros Q J Y.
 destruct (SpecSaveWires.checked _ Q) as (R&A&B&C).
 assert (F:forall i,(i<8)%nat -> good d st 238 (op (leaf q i)) (if Nat.eqb i j then contents st (bus j) else 0)).
 { intros i I. destruct (SpecSaveWires.data i I) as (W&U&S).
   pose proof (evaluate _ _ _ H W) as G. rewrite U in G.
   assert (D:proper 1 (gate q i)) by (unfold proper,gate;split;[exact A|];cbn [t offset size];lia).
   pose proof (CsrPathFreePayload.mask _ _ H _ _ _ _ (B _ I) D G) as M.
   fold (selected st q i) in M.
   destruct (Nat.eqb_spec i j) as [->|N];[now rewrite Y in M|].
   destruct (selected st q i) eqn:V;[exfalso;exact (N (unique _ _ H q i j Q I J V Y))|exact M]. }
 assert (P:forall i,(i<8)%nat -> good d st 238 (op (acc q i)) (if Nat.leb j i then contents st (bus j) else 0)).
 { induction i as [|i IH]; intro I.
   - replace (Nat.leb j O) with (Nat.eqb O j) by (destruct j;reflexivity). exact (F O I).
   - pose proof (CsrPathFreePayload.combine _ _ H _ _ _ _ _ (C i ltac:(lia)) (IH ltac:(lia)) (F _ I)) as V.
     destruct (Nat.leb_spec j i),(Nat.eqb_spec (S i) j),(Nat.leb_spec j (S i));try lia;
     rewrite ?Z.lor_0_l,?Z.lor_0_r in V;exact V. }
 pose proof (P 7%nat ltac:(lia)) as G. rewrite (proj2 (Nat.leb_le j 7) ltac:(lia)) in G.
 rewrite <-R. exact (MatchFtqBus.same _ _ _ _ _ G).
Qed.
End Circuit.
Definition saved env (s:nat->IFF) q t m :=
 let n:=SpecCheckpoint.number (fst(s q)) in let st:=fst(s t) in
 (0<t<q)%nat /\ (m<8)%nat /\ MatchDecodeBus.powered (env t)=true /\
 flag st (id (SpecRegister.enable (SpecRegister.row n)))=true /\ selected st n m=true /\
 forall u,(t<u<q)%nat -> SpecCheckpoint.event env s n u=None.
Theorem restore init env s q t m r:
 DutTrace.legal init env s q -> 0<r<32 -> saved env s q t m ->
 SpecSwitch.restored (fst(s q)) r=StqFastTypeQBDVersion.read_at (fst(s t)) (8-m)%nat r.
Proof.
 intros L R (T&I&B&E&Y&N). apply (SpecCheckpoint.restore _ _ _ _ _ _ L).
 unfold SpecCheckpoint.saved. cbv zeta. exists t. refine (conj (proj2 T) (conj B (conj E (conj N _)))).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ t L ltac:(lia))) as [e G].
 assert (Q:(SpecCheckpoint.number (fst(s q))<32)%nat).
 { pose proof (proj1 (SpecRestore.address _ _ H)) as D.
   change (0<=word (fst(s q)) 236989<32) in D. unfold SpecCheckpoint.number. lia. }
 refine (eq_trans (f_equal (fun w=>SpecSwitch.slice (bitSlice w 0 231) r) (payload _ _ G _ _ Q I Y)) _).
 change (MatchExtract.cut (bitSlice (contents (fst(s t)) (bus m)) 0 (0+231)) (7*r) 7=
  StqFastTypeQBDVersion.read_at (fst(s t)) (8-m)%nat r).
 rewrite (MatchExtract.nested _ 0 231) by lia.
 exact (CsrPathIqVersionSnap.tag _ _ m r G I ltac:(lia)).
Qed.
End CsrPathIqVersionRestore.
