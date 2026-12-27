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
Module LdOwnerOrigin.
Definition decode i := nth i MatchDispatch.dispatch MatchDispatch.lane0.
Definition kind_at st i := pick st 5 (MatchDispatch.f21 (decode i)).
Definition assigned st i := (RobDispatch.index st i, pick st 1 (MatchDispatch.f15 (decode i)) mod 2).
Definition linked (p:decoder*src) (i:nat) :=
 id (kind (fst p)) = key (MatchDispatch.f21 (decode i)) /\
 offset (MatchDispatch.f21 (decode i)) = None /\
 id (rid (snd p)) = nth i RobDispatch.destination 0 /\
 id (ebit (snd p)) = key (MatchDispatch.f15 (decode i)) /\
 offset (MatchDispatch.f15 (decode i)) = None.
Lemma links : Forall (fun p => exists i,(i<8)%nat /\ linked p i) lanes.
Proof.
 apply Forall_cons;[exists 7%nat;split;[lia|repeat split]|].
 apply Forall_cons;[exists 6%nat;split;[lia|repeat split]|].
 apply Forall_cons;[exists 5%nat;split;[lia|repeat split]|].
 apply Forall_cons;[exists 4%nat;split;[lia|repeat split]|].
 apply Forall_cons;[exists 3%nat;split;[lia|repeat split]|].
 apply Forall_cons;[exists 2%nat;split;[lia|repeat split]|].
 apply Forall_cons;[exists 1%nat;split;[lia|repeat split]|].
 apply Forall_cons;[exists 0%nat;split;[lia|repeat split]|].
 constructor.
Qed.
Definition pair x := (cut x 7 7 mod 128,cut x 6 1 mod 2).
Lemma fields st r : pair (code st r) = (word st (id (rid r)) mod 128,word st (id (ebit r)) mod 2).
Proof.
 unfold pair,code,grab.
 repeat (rewrite cut_split by lia;
   cbv [Z.ltb Z.compare Pos.compare Pos.compare_cont Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double Z.pred_double Z.succ_double Z.double Pos.add Pos.add_carry Pos.succ]).
 repeat rewrite cut_zero by lia. change (2^7) with 128. change (2^1) with 2.
 now rewrite !Zmod_mod.
Qed.
Lemma slot r : In r LdOwnerPaths.lanes -> exists i xs, certified r (i,xs).
Proof.
 pose proof validated as T. remember LdOwnerPaths.lanes as rs.
 clear Heqrs. induction T;[contradiction|]. intros [E|I];[|exact (IHT I)].
 subst. destruct y as [i xs]. exists i,xs. exact H.
Qed.
Definition reports st p :=
 exists i,(i<8)%nat /\ linked p i /\ (kind_at st i=5 \/ kind_at st i=18) /\
 pair (code st (snd p)) = assigned st i.
Lemma candidates d st i : observed d st -> 0<=i<8 ->
 Forall (reports st) (selected st i lanes).
Proof.
 intros H I. apply Forall_forall. intros [p r] A. unfold selected in A.
 apply filter_In in A as [T V].
 destruct (proj1 (Forall_forall _ _) legal_inputs _ T) as [o [O K]].
 destruct (proj1 (Forall_forall _ _) links _ T) as [j [J W]].
 exists j. split;[exact J|]. split;[exact W|]. destruct W as [X [Y [R [S U]]]].
 unfold kind_at,assigned,RobDispatch.index,pick. rewrite Y,U,<- X,<- R,<- S,fields.
 split;[exact (classify d st H p i o I O K V)|reflexivity].
Qed.
Theorem dispatch d st q r : observed d st -> 0<=q<64 -> winner st q = Some r ->
 exists i,0<=i<8 /\ selected st i lanes <> [] /\
 Forall (reports st) (selected st i lanes) /\ dispatched st q = pair (vector st i lanes).
Proof.
 intros H B E. destruct (slot r (origin _ _ _ B E)) as [i [xs [I [C [L [M V]]]]]].
 cbn [fst snd] in I,C,L,M,V. destruct xs as [|x xs];[discriminate|].
 destruct (evaluate d st H i x xs lanes I C legal_inputs) as [[_ W] Q].
 exists i. split;[exact I|]. split.
 - intro Z. pose proof (LdOwnerWinner.no_fire d st H (map adapter (x::xs)) (en r)
    ltac:(rewrite length_map;exact L) (Q Z) V) as A.
   rewrite (LdOwnerEnable.enabled _ _ _ _ H B E) in A. discriminate.
 - split;[exact (candidates d st i H I)|].
   rewrite (packet_from _ _ H _ _ B E). unfold tag_pair,grab.

   pose proof (proj1 (Forall_forall _ _) sources _ (origin _ _ _ B E)) as [_ [U _]].
   rewrite <- M in W. change (rd d st (id (meta r)) = value 20 (vector st i lanes)) in W.
   rewrite (proj1 (Frame.typed _ _ H _ _ _ _ U)) in W. unfold word. rewrite W. reflexivity.
Qed.
Theorem recent start0 env snapshots j q k :
 DutTrace.legal start0 env snapshots j -> 0<=q<64 -> latest snapshots j q = Some k ->
 let st := fst (snapshots k) in
 exists i,0<=i<8 /\ selected st i lanes <> [] /\
 Forall (reports st) (selected st i lanes) /\
 identity (fst (snapshots j)) q = pair (vector st i lanes).
Proof.
 intros L B E st. destruct (LdOwnerWinner.recent _ _ _ _ _ _ L B E) as [r [W _]].
 destruct (proj1 (most_recent _ _ _ _) E) as [K _].
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ k L ltac:(lia))) as [d H].
 rewrite (reconstructed _ _ _ _ q L B). unfold provenance. rewrite E.
 exact (dispatch d st q r H B W).
Qed.
Theorem single st i p : selected st i lanes = [p] -> reports st p ->
 exists j,(j<8)%nat /\ (kind_at st j=5 \/ kind_at st j=18) /\ pair (vector st i lanes) = assigned st j.
Proof.
 intros S [j [J [_ [K P]]]]. exists j. split;[exact J|]. split;[exact K|].
 unfold vector. rewrite S. cbn [fold_right map]. now rewrite Z.lor_0_r.
Qed.
End LdOwnerOrigin.
