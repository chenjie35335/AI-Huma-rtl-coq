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
From Huma Require Import HumaDutEdge HumaDutLoadCore HumaDutReadZero HumaDutMatchDecodeBus
 HumaDutRobDoneHead HumaDutRobDoneCursor HumaDutCsrIrq HumaDutReadRoute HumaDutIssueHistory HumaDutMatchPipeEdge HumaDutPipelineIssue.
From Huma Require Import HumaDutPipelineOccupancy HumaDutNpcDeepLdIqStage HumaDutNpcDeepLdIqReady HumaDutNpcDeepLdIqOcc HumaDutWbRobMask HumaDutGprPermitPins HumaDutGprPositiveMask HumaDutStq HumaDutRobFlags HumaDutReclaim HumaDutNpcBankCheck HumaDutResultCheck.
From Huma Require Import HumaDutNpcDeepLdIqLayout HumaDutNpcDeepLdIqActive HumaDutNpcDeepLdIqWrite
 HumaDutNpcDeepLdIqRead HumaDutNpcDeepLdIqOneHot HumaDutNpcDeepLdIqStay HumaDutNpcDeepLdIqPop
 HumaDutNpcDeepLdIqExclusive HumaDutNpcDeepLdIqOrder HumaDutNpcDeepLdIqAllocated HumaDutNpcDeepLdIqSingle
 HumaDutNpcDeepLdIqGrant HumaDutNpcDeepLdIqCurrent HumaDutNpcDeepLdIqEdge HumaDutNpcDeepLdIqFf
 HumaDutNpcDeepLdPulse HumaDutNpcDeepLdSample HumaDutNpcDeepLdLine HumaDutGprIqMask
 HumaDutWbRobRetained HumaDutGprOpIqPacket HumaDutMatchExtract.
Import Bus LoadLogic ReadZero NpcDeepLdIqLayout NpcDeepLdIqReady NpcDeepLdIqStage NpcDeepLdIqStay
  WbRobRetained NpcDeepLdIqEdge.
From Huma Require Import HumaDutNpcDeepLdIqHistory HumaDutNpcDeepLdIqCount HumaDutNpcDeepLdIqDispatch
 HumaDutNpcDeepLdIqTree HumaDutNpcDeepLdIqRoute HumaDutNpcDeepLdIqRequest
 HumaDutRobDoneEnqueue HumaDutRobDoneDispatch HumaDutWbRobEnqueue HumaDutStqWrite HumaDutMatchTree
 HumaDutLdOwnerOrigin HumaDutMatchDispatch HumaDutNpcDeepLdArrival HumaDutLdOwnerHistory HumaDutMatchPipeEdge.
Import NpcDeepLdIqHistory NpcDeepLdSample.
From Huma Require Import HumaDutNpcDeepLdIqOrigin HumaDutNpcDeepLdIntact HumaDutNpcDeepLdWindow HumaDutNpcDeepLdState HumaDutLdOwnerRead HumaDutWbRobTransition HumaDutWbRobFall HumaDutStqFastTypeQPlain HumaDutNpcDeepPartGeneration.
Import NpcDeepLdIqOrigin NpcDeepLdWindow NpcDeepLdIntact NpcDeepLdArrival.
From Huma Require Import HumaDutNpcDeepLdIqUnique HumaDutNpcDeepLifeWait HumaDutRobDoneGrant HumaDutCsrIrq HumaDutReadRoute.
From Huma Require Import HumaDutNpcDeepLdIqTagStep HumaDutNpcDeepLdIqLive HumaDutNpcDeepLdIqMaskPins
 HumaDutStqFastTypeQBClear HumaDutStqFastTypeQBTrace HumaDutStqFastTypeQBDispatch HumaDutStqFastTypeQBOr
 HumaDutStqFastTypeQBMatrix HumaDutRobDoneOffers HumaDutMatchFtqLogic HumaDutNpcDeepMaskBase.

From Huma Require Import HumaDutNpcDeepLdIqLifetime HumaDutNpcDeepLdArmed HumaDutExLoadAgUpdate HumaDutLdOwnerUpdate.
Import NpcDeepLdArmed.

From Huma Require Import HumaDutNpcDeepLdIqGuard HumaDutLdOwnerPins HumaDutStqUpdate
 HumaDutLdOwnerPaths HumaDutLdOwnerMux HumaDutLdOwnerEnable HumaDutLdOwnerWinner
 HumaDutLdOwnerMatrix HumaDutLdOwnerClass HumaDutLdOwnerMatrixRead HumaDutLdOwnerShift
 HumaDutLdOwnerRank HumaDutLdOwnerUnique HumaDutNpcDeepLdPosition HumaDutRobDoneTally.
Import Stq StqUpdate StqWrite LdOwnerPaths LdOwnerMux LdOwnerMatrix LdOwnerClass
 LdOwnerMatrixRead LdOwnerShift LdOwnerHistory NpcDeepLdIqGuard.

From Huma Require Import HumaDutNpcDeepLdIqSources.
Module NpcDeepLdIqCard.
Import NpcDeepLdIqOrigin.
Definition sent st:=filter (fun m=>RobTally.take st m && flag_of st (NpcDeepLdIqRequest.fire m)) (seq 0 8).
Definition labels:=map Z.of_nat (seq 0 64).
Definition rows st:=filter (fun q=>LdOwnerUpdate.allocated st q && negb (NpcDeepLdState.busy st q))
 labels.
Definition enough st:=(List.length (sent st)<=List.length (rows st))%nat.
Lemma sent_iff st m: In m (sent st) <-> fired st m.
Proof.
 unfold sent,fired,RobEnqueue.active. rewrite filter_In,in_seq,andb_true_iff. intuition lia.
Qed.
Lemma unique st:NoDup (rows st).
Proof.
 apply NoDup_filter. unfold labels. generalize (seq_NoDup 64 0). generalize (seq 0 64). intros l H.
 induction H as [|x xs N D IH];[constructor|]. simpl. constructor;[|exact IH].
 rewrite in_map_iff. intros (y&Y&T). apply N. now rewrite <- (Nat2Z.inj _ _ Y).
Qed.
Lemma bounded q:In q labels -> 0<=q<64.
Proof. unfold labels. rewrite in_map_iff. intros [n [<- Q]]. apply in_seq in Q;lia. Qed.
Local Opaque labels.
Lemma row st q:In q (rows st) -> 0<=q<64 /\ LdOwnerUpdate.allocated st q=true /\ NpcDeepLdState.busy st q=false.
Proof.
 intros R. unfold rows in R. apply filter_In in R as [X R]. split;[exact (bounded _ X)|]. rewrite andb_true_iff,negb_true_iff in R. exact R.
Qed.
Local Opaque rows sent.
Lemma covers d st l:observed d st -> incl l (rows st) -> exists xs,
 map (NpcDeepLdIqOrigin.addr st) xs=l /\ incl xs (sent st) /\
 (forall m,In m xs -> LdOwnerHistory.dispatched st (NpcDeepLdIqOrigin.addr st m)=LdOwnerOrigin.assigned st m).
Proof.
 intro H. induction l as [|q qs IH];intros B.
 - exists []. split;[reflexivity|]. split;[intros m M;contradiction|intros m M;contradiction].
 - destruct (row _ _ (B q (or_introl eq_refl))) as [Q [A _]].
   destruct (NpcDeepLdIqSources.allocated _ _ H _ Q A) as (m&F&E&D).
   destruct (IH ltac:(intros x X;apply B;now right)) as (xs&W&I&U).
   exists (m::xs). cbn [map]. rewrite E,W. split;[reflexivity|]. split.
   + intros i [<-|T];[apply sent_iff;exact F|apply I;exact T].
   + intros i [<-|T];[now rewrite E|apply U;exact T].
Qed.
Lemma align d st:observed d st -> enough st -> vacancy st /\ placement st.
Proof.
 intros H B. destruct (covers _ _ _ H (incl_refl _)) as (xs&W&I&U).
 assert (N:NoDup xs) by (apply (NoDup_map_inv (NpcDeepLdIqOrigin.addr st));rewrite W;apply unique).
 assert (J:incl (sent st) xs).
 { apply NoDup_length_incl;[exact N| |exact I].
   rewrite <- (length_map (NpcDeepLdIqOrigin.addr st) xs),W. exact B. }
 assert (K:forall m,fired st m -> In (NpcDeepLdIqOrigin.addr st m) (rows st)).
 { intros m F. rewrite <-W. apply in_map. apply J,sent_iff. exact F. }
 split.
 - intros q Q A. destruct (NpcDeepLdIqSources.allocated _ _ H _ Q A) as (m&F&E&D).
   specialize (K _ F). rewrite E in K. exact (proj2 (proj2 (row _ _ K))).
 - intros m F _ q Q. split.
   + specialize (K _ F). exact (proj1 (proj2 (row _ _ K))).
   + apply U,J,sent_iff. exact F.
Qed.
Definition local (env:nat->State) (s:nat->IFF) j:=
 (forall u,(0<u<j)%nat -> enough (fst(s u))) /\ NpcDeepLdIqUnique.isolated s j.
Theorem reduce init env s j:DutTrace.legal init env s j ->
 local env s j -> NpcDeepLdIqGuard.local env s j.
Proof.
 intros L [A B]. split;[|exact B]. intros u U.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ u L ltac:(lia))) as [d H].
 exact (align _ _ H (A _ U)).
Qed.
Theorem fresh init env s j n:DutTrace.legal init env s j ->
 StqFastTypeQPlain.no_atomic s j -> local env s j -> NpcDeepPartGeneration.fresh s j n.
Proof. intros L N A. exact (NpcDeepLdIqGuard.fresh _ _ _ _ _ L N (reduce _ _ _ _ L A)). Qed.
End NpcDeepLdIqCard.
