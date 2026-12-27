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
From Huma Require Import HumaDutStqFastTypeQBAlive HumaDutStqFastTypeQBLaneDrop HumaDutStqFastTypeQBFireRoute HumaDutReadRoute HumaDutRobDoneBase.
From Huma Require Import HumaDutStqFastTypeQBPipeDecode HumaDutRobDoneTally HumaDutRobDoneGrant HumaDutRobDoneSend HumaDutCsrIrq HumaDutStqFastTypeQBNoKill HumaDutResetOffers HumaDutResetRename HumaDutStateNextOnce HumaDutRobDoneHead HumaDutNpcNextCache.
From Huma Require Import HumaDutStqFastTypeQBPipeOffer .
From Huma Require Import HumaDutStqFastTypeQBPipeStop HumaDutRobDoneEnqueue.
From Huma Require Import HumaDutStqFastTypeQBPipeReady HumaDutMatchPath HumaDutStqFastTypeQBLaneOrder HumaDutStqFastTypeQBChronology HumaDutStqFastTypeQBOrder HumaDutStqFastTypeQBOrigin.
Module StqFastTypeQBPipeLive.
Import RobTally StqFastTypeQBOrigin StqFastTypeQBNoKill StqFastTypeQBFireRoute StqFastTypeQBValid
 StqFastTypeQBLaneOrder StqFastTypeQBOrder MatchPipeEdge.
Definition arrival env s r b q :=
 exists a,(a<=q)%nat /\ rename_time env s a=Some r /\ RobEnqueue.active (fst (s a)) b.
Lemma conservation start env s r b q :
 DutTrace.legal start env s q -> (S r<=q)%nat -> (b<8)%nat -> accepted (fst (s r)) b ->
 safe env s r q ->
 arrival env s r b q \/
 (valid (fst (s q)) b=true /\ decode_time env s q=Some r) \/
 (offer (fst (s q)) b=true /\ rename_time env s q=Some r).
Proof.
 intros L U I A S0. revert L S0. induction U as [|q U IH]; intros L S0.
 - destruct (S0 r ltac:(lia)) as (P&F&M). destruct A as (T&_&_&X).
   right;left. rewrite (StqFastTypeQBPipeDecode.advance _ _ _ _ _ L I P F M),T.
   cbn [decode_time at_cycle]. unfold at_cycle. rewrite P,T. auto.
 - pose proof (DutEdge.previous _ _ _ _ L) as L0.
   destruct (Frame.at_edge _ _ _ _ L0) as [d H].
   destruct (S0 q ltac:(lia)) as (P&F&M).
   destruct (IH L0 ltac:(intros x X;apply S0;lia)) as [(a&K&T&V)|[[V T]|[V T]]].
   + left. exists a. split;[lia|auto].
   + right. destruct (sent (fst (s q)) b) eqn:J.
     * apply andb_true_iff in J as [B R]. right.
       rewrite (StqFastTypeQBPipeOffer.advance _ _ _ _ _ L I P F M),R.
       cbn [rename_time at_cycle]. unfold at_cycle. rewrite P,R. auto.
     * assert (D:take_decode (fst (s q))=false).
       { destruct (take_decode _) eqn:E;[|reflexivity].
         rewrite (StqFastTypeQBPipeDecode.ready _ _ b H I E V) in J. discriminate. }
       left. rewrite (StqFastTypeQBPipeDecode.advance _ _ _ _ _ L I P F M),D,V,J.
       cbn [decode_time at_cycle]. unfold at_cycle. rewrite P,D. auto.
   + destruct (flag (fst (s q)) (nth b send 0)) eqn:J.
     * left. exists q. split;[lia|]. split;[exact T|exact (proj2 (RobSend.accept _ _ H b I) J)].
     * assert (D:take_rename (fst (s q))=false).
       { destruct (take_rename _) eqn:E;[|reflexivity].
         rewrite (proj1 (RobSend.accept _ _ H b I) (StqFastTypeQBPipeReady.ready H b I E V)) in J. discriminate. }
       right;right. rewrite (StqFastTypeQBPipeOffer.advance _ _ _ _ _ L I P F M),D,V,J.
       cbn [rename_time at_cycle]. unfold at_cycle. rewrite P,D. auto.
Qed.
Theorem before start env s r b t m q :
 DutTrace.legal start env s q -> (b<8)%nat -> accepted (fst (s r)) b ->
 safe env s r q -> younger r b t m -> rename_time env s q=Some t ->
 RobEnqueue.active (fst (s q)) m -> arrival env s r b q.
Proof.
 intros L I A S0 Y T V. unfold younger in Y.
 pose proof (StqFastTypeQBTime.rename_bound _ _ _ _ T) as B.
 destruct (conservation _ _ _ r b _ L ltac:(lia) I A S0) as [P|[[G D]|[G D]]];[exact P| |].
 - pose proof (StqFastTypeQBChronology.later _ _ _ _ T _ D).
   assert (r=t) by lia. subst r. pose proof (proj1 V).
   exact (False_rect _ (exhausted _ _ _ _ m b t L ltac:(lia) (active_offer _ _ _ _ _ L V) T D G)).
 - rewrite T in D. inversion D;subst.
   exists q. split;[lia|]. split;[assumption|]. split;[exact I|].
   destruct (Frame.at_edge _ _ _ _ L) as [d H]. rewrite (RobEnqueue.prefix _ _ H _ V b ltac:(lia)). exact G.
Qed.
End StqFastTypeQBPipeLive.
