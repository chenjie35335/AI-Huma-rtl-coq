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
From Huma Require Import HumaDutStqFastTypeQBOrigin .
From Huma Require Import HumaDutPipelineTimes HumaDutPipelineSampling.
Module StqFastTypeQBChronology.
Import MatchPipeEdge StqFastTypeQBTime StqFastTypeQBOrigin StqFastTypeQBPrefix.
Definition floor t (o:option nat):=forall u,o=Some u -> (t<=u)%nat.
Lemma later env s j t :
 rename_time env s j=Some t -> floor t (decode_time env s j).
Proof.
 intros T u E. destruct (proj1 (PipelineTimes.rename _ _ _ _) T) as (b&[B _]&D).
 exact (PipelineSampling.stage _ _ b j t u (Nat.lt_le_incl _ _ B) D
   (proj1 (PipelineTimes.decode _ _ _ _) E)).
Qed.
Lemma monotone env s a u t : (a<=u)%nat ->
 rename_time env s a=Some t -> floor t (rename_time env s u).
Proof.
 intros L T v V.
 apply (PipelineSampling.pipeline
   [(PipelineTimes.run env,PipelineTimes.renaming s);
    (PipelineTimes.run env,PipelineTimes.decoding s)] a u t v L).
 - destruct (proj1 (PipelineTimes.rename _ _ _ _) T) as (b&W&D).
   exists b. split;[exact W|exists t;split;[exact D|reflexivity]].
 - destruct (proj1 (PipelineTimes.rename _ _ _ _) V) as (b&W&D).
   exists b. split;[exact W|exists v;split;[exact D|reflexivity]].
Qed.
Definition born (s:nat->IFF) t i k:=now (fst (s t)) k=true \/
 exists b,(b<i)%nat /\ tag (fst (s t)) b k=true.
Lemma tagged start env s j u i k t :
 DutTrace.legal start env s j -> (0<u<=j)%nat -> RobEnqueue.active (fst (s u)) i ->
 0<=k<32 -> rename_time env s u=Some t ->
 (StqFastTypeQBTrace.tagged s j k u i <-> born s t i k /\ quiet s k t j).
Proof.
 intros L U A K T. pose proof (MatchPath.earlier _ _ _ _ u L ltac:(lia)) as J.
 destruct (dispatch _ _ _ _ _ J ltac:(lia) A) as (v&V&X&_&F). rewrite T in V. inversion V;subst v.
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ t J ltac:(lia))) as [d H].
 unfold StqFastTypeQBTrace.tagged. destruct u;[lia|].
 rewrite (renamed _ _ _ _ _ _ J (proj1 A) K),T.
 split.
 - intros [[v [W [Y [B C]]]] D]. inversion W;subst v.
   split;[exact (proj1 (accepted_tag _ _ _ _ H (proj1 A) K F (C t ltac:(lia))) B)|].
   intros x E. destruct (Nat.lt_ge_cases x (S u));[apply C|apply D];lia.
 - intros [B C]. split.
   + exists t. split;[reflexivity|]. split;[assumption|]. split.
     * exact (proj2 (accepted_tag _ _ _ _ H (proj1 A) K F (C t ltac:(lia))) B).
     * intros x E. apply C;lia.
   + intros x E. apply C;lia.
Qed.
End StqFastTypeQBChronology.
