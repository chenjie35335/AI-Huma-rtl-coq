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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchTree HumaDutMatchExtract HumaDutMatchPipe HumaDutMatchRename HumaDutMatchDecode
  HumaDutMatchFtqLogic HumaDutLoadCore HumaDutMatchLatch HumaDutMatchDispatch HumaDutStqWrite.
Import MatchTree MatchExtract MatchPipe LoadLogic.
From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchReplay.
Import MatchDecodeBus MatchReplay.
From Huma Require Import HumaDutMatchPipeEdge HumaDutStq HumaDutExLoadBits HumaDutStqFastTypeQBMatrix HumaDutStqFastTypeQBClear HumaDutStqFastTypeQBDispatch.
From Huma Require Import HumaDutStqFastTypeQBStage .
From Huma Require Import HumaDutStqFastTypeQBTransfer .
From Huma Require Import HumaDutStqFastTypeQBStageBits .
From Huma Require Import HumaDutStqFastTypeQBEdge HumaDutStqFastTypeQBTrace.
From Huma Require Import HumaDutStqFastTypeQBTime .
From Huma Require Import HumaDutStqFastTypeQBPrefix HumaDutReadRoute.
From Huma Require Import HumaDutStqFastTypeQBPack HumaDutStqFastTypeQBValid.
From Huma Require Import HumaDutStqFastTypeQBAlive HumaDutRobDoneOffers HumaDutRobDoneEnqueue HumaDutRobDoneTally HumaDutMatchPath.
Module StqFastTypeQBOrigin.
Import StqFastTypeQBValid StqFastTypeQBPack StqFastTypeQBPrefix MatchPipeEdge RobTally.
Definition accepted st i:=take_decode st=true /\ flag st 89879=false /\ flag st 236994=false /\ lane st i=true.
Definition source env (s:nat->IFF) j i o :=
 exists t, o=Some t /\ (t<j)%nat /\ powered (env t)=true /\ accepted (fst (s t)) i.
Lemma decode_source start env s j i : DutTrace.legal start env s (S j) -> (i<8)%nat ->
 valid (fst (s (S j))) i=true -> source env s (S j) i (decode_time env s (S j)).
Proof.
 intros L I. induction j as [|j IH];intro V;
 destruct (StqFastTypeQBAlive.prior _ _ _ _ _ L I V) as (P&F&M&A).
 - rewrite (begin_reset _ _ _ _ L) in P. discriminate P.
 - cbn [decode_time]. unfold at_cycle. rewrite P.
   destruct (take_decode (fst (s (S j)))) eqn:D.
   + exists (S j). repeat split;auto;lia.
   + destruct (IH (DutEdge.previous _ _ _ _ L) A) as (t&T&U&X&Y).
     exists t. split;[exact T|]. split;[lia|auto].
Qed.
Lemma offer_source start env s j i : DutTrace.legal start env s (S j) -> (i<8)%nat ->
 offer (fst (s (S j))) i=true -> source env s (S j) i (rename_time env s (S j)).
Proof.
 intros L I. induction j as [|j IH];intro V;
 destruct (offered_before _ _ _ _ _ L I V) as [P A].
 - rewrite (begin_reset _ _ _ _ L) in P. discriminate P.
 - cbn [rename_time]. unfold at_cycle. rewrite P.
   pose proof (DutEdge.previous _ _ _ _ L) as J.
   destruct (take_rename (fst (s (S j)))) eqn:D.
   + destruct (decode_source _ _ _ _ _ J I A) as (t&T&U&X&Y).
     exists t. split;[exact T|]. split;[lia|auto].
   + destruct (IH J A) as (t&T&U&X&Y).
     exists t. split;[exact T|]. split;[lia|auto].
Qed.
Lemma dispatch start env s j i : DutTrace.legal start env s j -> (0<j)%nat ->
 RobEnqueue.active (fst (s j)) i -> source env s j i (rename_time env s j).
Proof.
 intros L J [I A]. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct j;[lia|]. exact (offer_source _ _ _ _ _ L I (proj1 (proj1 (RobOffers.eligible _ _ H _ I A)))).
Qed.
Lemma accepted_tag d st i k : observed d st -> (i<8)%nat -> 0<=k<32 -> accepted st i ->
 StqFastTypeQBClear.cleared st k=false ->
 (StqFastTypeQBStageBits.ticket st i k=true <-> now st k=true \/ exists b,(b<i)%nat /\ tag st b k=true).
Proof.
 intros H I K (_&_&_&V) C. rewrite (born H i k I K C),(available H i I V). tauto.
Qed.
End StqFastTypeQBOrigin.
