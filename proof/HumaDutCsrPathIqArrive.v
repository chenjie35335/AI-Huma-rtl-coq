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
From Huma Require Import HumaDutStqFastTypeQBDSample HumaDutWbRobRetained.
Module CsrPathIqArrive.
Import RobTally StqFastTypeQBOrigin StqFastTypeQBNoKill StqFastTypeQBFireRoute
 StqFastTypeQBOrder MatchPipeEdge StqFastTypeQBDSample.
Definition frozen env (s:nat->IFF) q a :=
 forall x,(q<x<a)%nat -> take_rename (fst(s x))=false /\ powered (env x)=true.
Definition reached env s q b u :=
 exists a,(q<a<=u)%nat /\ RobEnqueue.active (fst(s a)) b /\ frozen env s q a.
Lemma progress init env s q b u:
 DutTrace.legal init env s u -> (q<u)%nat -> (b<8)%nat ->
 sent (fst(s q)) b=true -> safe env s q u ->
 reached env s q b u \/ (offer (fst(s u)) b=true /\ frozen env s q u).
Proof.
 intros L U I R S0. change (S q<=u)%nat in U.
 revert L S0. induction U as [|u U IH];intros L S0.
 - right. destruct (S0 q ltac:(lia)) as (P&F&M). apply andb_true_iff in R as [V T].
   rewrite (StqFastTypeQBPipeOffer.advance _ _ _ _ _ L I P F M),T. split;[exact V|intros x X;lia].
 - pose proof (DutEdge.previous _ _ _ _ L) as L0.
   destruct (Frame.at_edge _ _ _ _ L0) as [d H].
   destruct (S0 u ltac:(lia)) as (P&F&M).
   destruct (IH L0 ltac:(intros x X;apply S0;lia)) as [(a&K&T&V)|[V T]].
   + left. exists a. split;[lia|auto].
   + destruct (flag (fst (s u)) (nth b send 0)) eqn:J.
     * left. exists u. split;[lia|]. split;[exact (proj2 (RobSend.accept _ _ H b I) J)|exact T].
     * assert (D:take_rename (fst (s u))=false).
       { destruct (take_rename _) eqn:E;[|reflexivity].
         rewrite (proj1 (RobSend.accept _ _ H b I) (StqFastTypeQBPipeReady.ready H b I E V)) in J. discriminate. }
       right. rewrite (StqFastTypeQBPipeOffer.advance _ _ _ _ _ L I P F M),D,V,J.
       split;[reflexivity|]. intros x X. destruct (Nat.eq_dec x u) as [->|N];[auto|apply T;lia].
Qed.
Lemma dispatched init env s q b a:
 DutTrace.legal init env s a -> (q<a)%nat -> RobEnqueue.active (fst(s a)) b ->
 sent (fst(s q)) b=true -> frozen env s q a -> exists e,sampling env s a b e q.
Proof.
 intros L K A S0 F.
 destruct (StqFastTypeQBOrigin.dispatch _ _ _ _ _ L ltac:(lia) A) as (e&D&_).
 destruct (held _ _ _ _ _ _ L (proj1 A) D) as (h&W&_).
 assert (h=q).
 { destruct W as (Y&_&R&_&N&_). apply andb_true_iff in S0 as [_ T].
   destruct (Nat.lt_trichotomy h q) as [B|[B|B]];[|assumption|].
   - rewrite (proj2 (N q ltac:(lia))) in T. discriminate.
   - rewrite (proj1 (F h ltac:(lia))) in R. discriminate. }
 subst h. now exists e.
Qed.
Theorem before init env s q b p m d u:
 DutTrace.legal init env s u -> RobEnqueue.active (fst(s u)) m ->
 sampling env s u m d p -> (b<8)%nat -> younger q b p m ->
 sent (fst(s q)) b=true -> safe env s q u ->
 exists a e, (q<a<=u)%nat /\ RobEnqueue.active (fst(s a)) b /\ sampling env s a b e q /\ younger a b u m.
Proof.
 intros L A (Y&_&R&_&F&_) I J D C. unfold younger in *.
 assert (T:reached env s q b u).
 { destruct (progress init env s q b u L ltac:(lia) I D C) as [G|[V Z]];[exact G|].
   assert (B:q=p).
   { destruct (Nat.eq_dec q p);[assumption|]. rewrite (proj1 (Z p ltac:(lia))) in R. discriminate. }
   destruct (Frame.at_edge _ _ _ _ L) as [g H].
   exists u. split;[lia|]. split;[|exact Z]. split;[assumption|].
   exact (eq_trans (RobEnqueue.prefix _ _ H _ A b ltac:(lia)) V). }
 destruct T as (a&K&B&Z).
 destruct (dispatched _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ a L (proj2 K)) (proj1 K) B D Z) as (e&E).
 exists a,e. refine (conj K (conj B (conj E _))).
 destruct (Nat.eq_dec a u) as [->|N];[|lia]. destruct (Nat.eq_dec q p);[lia|].
 rewrite (proj1 (Z p ltac:(lia))) in R. discriminate.
Qed.
End CsrPathIqArrive.
