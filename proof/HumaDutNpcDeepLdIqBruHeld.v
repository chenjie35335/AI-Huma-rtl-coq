From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import Bus LoadLogic ReadZero.

From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchExtract HumaDutMatchTree
 HumaDutRobDoneEnqueue.

From Huma Require Import HumaDutRobDoneTally HumaDutNpcDeepPickCount HumaDutNpcDeepIqRoute.
From Huma Require Import HumaDutNpcDeepPickOneHot HumaDutNpcDeepIqHistory HumaDutNpcDeepIqLayout
 HumaDutRobDoneExecute.
From Huma Require Import HumaDutNpcDeepIqStage.
From Huma Require Import HumaDutNpcDeepBackRead.
From Huma Require Import HumaDutNpcDeepPickOrder HumaDutNpcDeepIqActive HumaDutNpcDeepPickRequest.
From Huma Require Import HumaDutNpcDeepPickAssignment.
From Huma Require Import HumaDutNpcDeepIqRead HumaDutNpcDeepIqWrite HumaDutNpcDeepIqTree
 HumaDutGprOpIqPacket HumaDutRobDoneIssueData.
From Huma Require Import HumaDutNpcDeepPickOneHot.

From Huma Require Import HumaDutNpcDeepTagStep HumaDutNpcDeepEpochUnique HumaDutNpcDeepLifeGiven
 HumaDutNpcDeepPickCapacity.

From Huma Require Import HumaDutNpcDeepSrcPins HumaDutNpcDeepLdIqBruPermit
 HumaDutNpcDeepLdIqBruStep HumaDutNpcDeepBackRead HumaDutNpcDeepLifeRow HumaDutNpcDeepPickOneHot HumaDutNpcDeepIqRead.
Module NpcDeepLdIqBruHeld.
Import ReadZero MatchTree MatchExtract NpcDeepIqLayout NpcDeepIqTree NpcDeepTagStep.
Lemma loaded init env s t m i :
 DutTrace.legal init env s (S t) -> let st:=fst(s(S t)) in RobEnqueue.active st m ->
 NpcDeepLifeGiven.branch st m -> (i<32)%nat ->
 pick st 1 (put i (NpcDeepPickAssignment.port st m))=1 ->
 cut (NpcDeepTagStep.take st i) 126 1=0.
Proof.
 intros L st B Br I W. destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 pose proof (proj1 B) as M.
 pose proof (NpcDeepEpochUnique.fire _ _ _ H M Br) as F.
 pose proof (NpcDeepPickCapacity.fits _ _ H _ B F) as J.
 pose proof (proj1 (RobTally.range (NpcDeepPickRank.req st) m)) as V.
 pose proof (NpcDeepPickRequest.selected d st H m _ B F J (eq_sym (Z2Nat.id _ V))) as O.
 pose proof (NpcDeepPickOrder.selected _ _ H _ _ I J W) as Put.
 pose proof (NpcDeepIqActive.fire d _ i _ H I Put) as A.
 unfold NpcDeepTagStep.take. rewrite A. unfold NpcDeepIqStage.fresh.
 rewrite (NpcDeepIqWrite.write _ _ _ _ H I Put),(NpcDeepIqHistory.port_eq _ J),
  (NpcDeepIqRoute.forwarded _ _ H _ _ M O).

 rewrite GprOpIqPacket.high by lia.
 assert (Y:seek (bus m) 129 1=Some (id (NpcDeepSrcPins.pair (NpcDeepSrcPins.row m)),1))
   by (do 8 (destruct m;[reflexivity|]);lia).
 pose proof (well_bus _ M) as T. pose proof (proj1 (wires _ M)) as U.
 change (cut (contents st (bus m)) 129 1=0).
 rewrite (extract _ _ 129 1 _ _ T ltac:(lia) ltac:(lia) ltac:(rewrite U;lia) Y).
 exact (NpcDeepLdIqBruPermit.permit _ _ _ _ _ L M Br).
Qed.
Import MatchDecodeBus NpcDeepIqHistory.
Lemma prior init env s t j m i :
 DutTrace.legal init env s j -> bound s t j i ->
 (forall q,(S t<=q<j)%nat -> powered (env q)=true) ->
 let st:=fst(s(S t)) in
 RobEnqueue.active st m -> NpcDeepLifeGiven.branch st m ->
 pick st 1 (put i (NpcDeepPickAssignment.port st m))=1 ->
 cut (held (fst(s j)) i) 126 1=0.
Proof.
 induction j as [|j IH]; intros L [T [I A]] P st B Br V;[lia|].
 pose proof (DutEdge.previous _ _ _ _ L) as G.
 rewrite (NpcDeepLdIqBruStep.step _ _ _ _ _ L I (P j ltac:(lia))).
 destruct (Nat.eq_dec j (S t)) as [->|J].
 - exact (loaded _ _ _ _ _ _ G B Br I V).
 - unfold NpcDeepTagStep.take. rewrite (A j ltac:(lia)).
   exact (IH G ltac:(split;[lia|split;[exact I|intros;apply A;lia]]) ltac:(intros;apply P;lia) B Br V).
Qed.
Theorem read init env s j l :
 DutTrace.legal init env s j -> (0<j)%nat -> flag (fst(s j)) (RobExecute.issued l)=true ->
 cut (word (fst(s j)) (RobIssueData.channel l)) 126 1=0.
Proof.
 intros L J0 D.
 destruct (NpcDeepLifeGiven.issued _ _ _ _ _ L J0 D) as (t&m&_&(i&H&M&Y)&Br&B&_).
 destruct (Frame.at_edge _ _ _ _ L) as [e J].
 pose proof (proj1 (proj2 H)) as I.
 pose proof (NpcDeepLifeRow.duration _ _ _ _ _ _ L H
  (NpcDeepBackRead.current _ _ l _ J I Y)) as R.
 rewrite (showChannel l),(NpcDeepIqRead.read _ _ _ _ J (idxBound l)
    (NpcDeepPickOneHot.selected _ _ _ _ J (idxBound l) I Y)).

 exact (prior _ _ _ _ _ _ _ L H (fun q Q=>proj1 (R q Q)) B Br M).
Qed.
End NpcDeepLdIqBruHeld.
