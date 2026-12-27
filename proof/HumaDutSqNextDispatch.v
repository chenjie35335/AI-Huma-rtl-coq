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
From Huma Require Import HumaDutSqNextUpdate HumaDutMatchTree HumaDutMatchDispatch
 HumaDutMatchMux HumaDutMatchRoutes HumaDutMatchLatch HumaDutMatchPath HumaDutReadZero.
Import SqNextUpdate MatchMux MatchDispatch.
Module SqNextDispatch.
Definition bank b := nth b MatchRoutes.banks [].
Definition packet_kind st b := match chosen st (bank b) with
 | Some r => pick st 5 (f21 r)
 | None => 0 end.
Definition early_kind before st b := match chosen st (bank b) with
 | Some r => cut (word before (MatchLatch.source r)) 109 5
 | None => 0 end.
Lemma layout_read d st r : observed d st -> MatchTree.well (MatchDispatch.layout r) ->
 let x := MatchTree.contents st (MatchDispatch.layout r) in
 cut x 0 5 = pick st 5 (f21 r) /\ cut x 5 1 = 0.
Proof.
 intros H T x.
 assert (A:proper 5 (f21 r)).
 { cbn [MatchTree.well MatchDispatch.layout] in T. tauto. }
 pose proof (proj1 (good_tap d st H 5 _ ltac:(lia) A)) as X.
 unfold x. cbn [MatchTree.contents MatchTree.width_of_tree MatchDispatch.layout].
 repeat (rewrite cut_split by lia;
    cbv [Z.ltb Z.compare Pos.compare Pos.compare_cont Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double Z.pred_double Z.succ_double Z.double Pos.add Pos.add_carry Pos.succ]).
 rewrite cut_zero by lia. rewrite (Z.mod_small _ _ X). split;reflexivity.
Qed.
Lemma located b l : (b<8)%nat -> (l<16)%nat ->
 Stq.id (payload (route b l)) = MatchPath.headbank (bank b).
Proof.
 intros B L. assert (K:forallb (fun j => forallb (fun k =>
 Stq.id (payload (route j k)) =? MatchPath.headbank (bank j)) (seq 0 16)) (seq 0 8) = true)
 by (vm_compute;reflexivity).
 rewrite forallb_forall in K. specialize (K b ltac:(apply in_seq;lia)).
 rewrite forallb_forall in K. apply Z.eqb_eq. apply K. apply in_seq;lia.
Qed.
Lemma routed b : (b<8)%nat -> MatchRoutes.routed_bank (bank b).
Proof.
 intro B. apply (proj1 (Forall_forall _ _) MatchRoutes.all).
 apply nth_In. exact B.
Qed.
Lemma decoded d st b l :
 observed d st -> (b<8)%nat -> (l<16)%nat ->
 cut (packet st (route b l)) 0 5 = packet_kind st b /\
 cut (packet st (route b l)) 5 1 = 0.
Proof.
 intros H B L. unfold packet,packet_kind. rewrite (located b l B L).
 destruct (routed b B) as [V P].
 destruct (bank b) as [|p tail];[discriminate P|].
 assert (T : Forall (fun r => MatchTree.well (MatchDispatch.layout r)) (map src_lane (p::tail))).
 { rewrite P. apply Forall_rev. exact MatchDispatch.checked. }
 pose proof (proj2 (decode d st H _ V (proj1 (Forall_map _ _ _) T))) as A.
 change (rd d st (ReadZero.id (res p)) = value 146 (MatchMux.eval st (p::tail))) in A.
 rewrite (proj1 (typed _ _ H _ _ _ _ (ReadZero.width_of _ _ _ (proj1 V)))) in A.
 cbn [MatchPath.headbank]. unfold word. rewrite A.
 change (cut (MatchMux.eval st (p::tail)) 0 5 = match chosen st (p::tail) with Some r => pick st 5 (f21 r) | None => 0 end /\ cut (MatchMux.eval st (p::tail)) 5 1 = 0).
 unfold MatchMux.eval. destruct (chosen st (p::tail)) as [r|] eqn:E;[|split;reflexivity].
 apply (layout_read d st r H). apply (proj1 (Forall_forall _ _) T). exact (selected st _ _ E).
Qed.
Lemma ff : Forall (fun r => Capture.ff 5 (f21 r) (MatchLatch.whole r 109)) dispatch.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Lemma earlier start env snapshots j b :
 DutTrace.legal start env snapshots (S j) -> (b<8)%nat ->
 packet_kind (fst (snapshots (S j))) b = early_kind (fst (snapshots j)) (fst (snapshots (S j))) b.
Proof.
 intros L B. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 unfold packet_kind,early_kind. destruct (chosen _ _) as [r|] eqn:E; [|reflexivity].
 pose proof (selected _ _ _ E) as A. rewrite (proj2 (routed b B)) in A.
 apply in_rev in A. rewrite (Capture.capture _ _ _ H U _ _ _ (proj1 (Forall_forall _ _) ff _ A)).
 reflexivity.
Qed.
Theorem allocated start0 env snapshots j b l :
 DutTrace.legal start0 env snapshots (S j) -> (b<8)%nat -> (l<16)%nat ->
 let st := fst (snapshots j) in let after := fst (snapshots (S j)) in
 let t := route b l in let u := start b l in
 running st = true -> fire st t = true ->
 word after (u+15) = packet_kind st b /\ word after (u+7) = 0.
Proof.
 intros L B I st after t u R F.
 destruct (SqNextUpdate.on_trace _ _ _ _ _ _ L B I) as [A [C _]].
 unfold next in A,C. fold st t u after in A,C. rewrite R,F in A,C. rewrite A,C.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 exact (decoded d st b l H B I).
Qed.
End SqNextDispatch.
