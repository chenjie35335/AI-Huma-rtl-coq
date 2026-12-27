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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutPc HumaDutLdEnable HumaDutLdTrace
  HumaDutSlotsBank2 HumaDutCapture2 HumaDutStqTrace HumaDutStqProtocol
  HumaDutStqCommit HumaStore HumaDutReadRoute.
Import LoadLogic.
From Huma Require Import HumaDutWalkPorts HumaDutNpcRob.
From Huma Require Import HumaDutNpc HumaDutNpcCert HumaDutNpcTrace
 HumaDutMemoryValid HumaDutReclaim HumaDutSlotsBank0 HumaDutCapture0 HumaDutContNextPrefix.
Import MemoryValid.
From Huma Require Import HumaDutContNextGate.
Import ContGate.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqRead HumaDutStqArray
  HumaDutSqWbd HumaDutSqPrefix HumaDutExLoadRob HumaDutExLoadRetire.
Import Stq.
From Huma Require Import HumaDutMemReady.
Import MemReady.
From Huma Require Import HumaDutMemReadyRing HumaDutMemReadyStore
  HumaDutSqNextPermit HumaDutSqNextWb HumaDutSqNextControl HumaDutSqCursor HumaDutSqNormal
  HumaDutSqGates HumaDutModeEvent HumaDutContNextHistory HumaDutIrqWindow
  HumaDutRobDone HumaDutRobDoneBase HumaDutRobDoneGrant HumaDutRobDonePhysical
  HumaDutRobDoneCursor HumaDutRobDoneIndex HumaDutRobDonePort.
From Huma Require Import HumaDutMemReadyDone.
Module MemReadyPermit.
Import StqTrace SqNextPermit.
Definition fired (pulse:State->Z->bool) (s:nat->IFF) j q :=
  exists k, (k<j)%nat /\ pulse (fst (s k)) q=true /\
    forall t, (k<=t<j)%nat -> SqNextWb.live (fst (s t)) q=true.
Lemma seen_iff pulse s j q : seen pulse s j q=true <-> fired pulse s j q.
Proof.
  induction j as [|j IH].
  - split;[discriminate|intros [k [K _]];lia].
  - cbn [seen]. rewrite andb_true_iff,orb_true_iff,IH.
    split.
    + intros [A [B|[k [K [B T]]]]].
      * exists j. split;[lia|]. split;[exact B|]. intros t V. replace t with j by lia. exact A.
      * exists k. split;[lia|]. split;[exact B|]. intros t V.
        destruct (Nat.eq_dec t j) as [->|N];[exact A|apply T;lia].
    + intros [k [K [B T]]]. split;[apply T;lia|].
      destruct (Nat.eq_dec k j) as [->|N];[left;exact B|].
      right. exists k. split;[lia|]. split;[exact B|]. intros t V. apply T;lia.
Qed.
Definition accepted (s:nat->IFF) j i :=
  let st:=fst (s j) in
  (forall k, (k<=i)%nat -> StqCommit.rob_store st k=true ->
    qid st k=SqCursor.position st k /\ fired SqNextWb.completed s j (SqCursor.position st k)) /\
  open_slot (controls s j (SqCursor.position st i)).
Lemma permission start env s j i :
  DutTrace.legal start env s j -> (i<8)%nat ->
  let st:=fst (s j) in rst st=true -> StqProtocol.committing st i=true ->
  (StqProtocol.permitted st i=true <-> accepted s j i).
Proof.
  intros L I st R C. assert (J:j<>O).
  { intro X. subst j. unfold st in R. now rewrite (ContHistory.reset_initial _ _ _ L) in R. }
  unfold StqProtocol.committing in C. apply andb_true_iff in C as [V _].
  assert (A:StqProtocol.permitted st i=true <-> contract s j i).
  { pose proof (SqNextPermit.on_trace _ _ _ _ _ L I) as T. fold st in T. rewrite T.
    destruct (Frame.at_edge _ _ _ _ L) as [d H].
    unfold SqNormal.ownership,StqProtocol.permitted. rewrite (SqPrefix.ready_eq d st H i I),SqPrefix.group,V.
    cbn [negb orb]. rewrite !andb_true_iff,orb_true_iff,!negb_true_iff. tauto. }
  rewrite A. unfold contract,owned,accepted. fold st.
  assert (M:forall q, written s j q=true <-> fired SqNextWb.completed s j q).
  { intro q. rewrite <- seen_iff. destruct j;[contradiction|reflexivity]. }
  split.
  - intros [K B]. split.
    + intros k N S. destruct (K k N S) as [P W]. rewrite <- P. exact (conj eq_refl (proj1 (M _) W)).
    + rewrite <- (proj1 (K i (Nat.le_refl i) V)). exact B.
  - intros [K B]. split.
    + intros k N S. destruct (K k N S) as [P W]. rewrite P. exact (conj eq_refl (proj2 (M _) W)).
    + rewrite <- (proj1 (K i (Nat.le_refl i) V)) in B. exact B.
Qed.
Definition ready (s:nat->IFF) j i :=
  let st:=fst (s j) in let q:=SqCursor.position st i in
  (SqCursor.committed st+SqCursor.count st i) mod 64<MemReadyRing.count st /\
  ff st q 21 1=1 /\ ff st q 11 1=1 /\ ff st q 3 1=1 /\ ff st q 13 1=0 /\
  (~fired SqNextControl.commit s j q) /\ ff st q 5 1=0 /\
  ff st q 15 7=ExLoadRetire.robno st i /\ ff st q 14 1=rob_flag st i.
Lemma identity st i :
  SqCursor.position st i=HumaStore.ptr (SqCursor.head st) (SqCursor.committed st+SqCursor.count st i).
Proof. unfold SqCursor.position,SqCursor.start. apply HumaStore.cursor_n_st. Qed.
Lemma readiness start env s j i :
  DutTrace.legal start env s j ->
  let st:=fst (s j) in rst st=true ->
  (MemReadyRing.ready st i <-> ready s j i).
Proof.
  intros L st R. assert (J:j<>O).
  { intro X. subst j. unfold st in R. now rewrite (ContHistory.reset_initial _ _ _ L) in R. }
  set (q:=SqCursor.position st i).
  assert (Q:0<=q<64) by (unfold q;rewrite identity;unfold HumaStore.ptr;apply Z.mod_pos_bound;lia).
  assert (X:(q-SqCursor.head st) mod 64=(SqCursor.committed st+SqCursor.count st i) mod 64).
  { unfold q. rewrite identity. unfold HumaStore.ptr.
    rewrite Zminus_mod_idemp_l by lia. f_equal. lia. }
  assert (K:ff st q 1 1=0 <-> ~fired SqNextControl.commit s j q).
  { rewrite <- seen_iff, <- (proj2 (proj2 (reconstruction _ _ _ _ _ L Q) J)).
    unfold SqNextWb.committed. fold st. rewrite Z.eqb_eq.
    assert (0<=ff st q 1 1<2) by (unfold ff;apply Z.mod_pos_bound;lia). lia. }
  unfold MemReadyRing.ready,ready. fold st q. rewrite X,K. reflexivity.
Qed.
End MemReadyPermit.
