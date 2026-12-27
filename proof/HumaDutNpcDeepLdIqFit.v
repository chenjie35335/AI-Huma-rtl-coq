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

From Huma Require Import HumaDutNpcDeepLdIqSources HumaDutNpcDeepLdIqCard
 HumaDutArbMarks HumaDutStqDataForward HumaDutSqNextWaveCert HumaDutSqNextCert
 HumaDutExLoadAgSelect HumaDutRobDoneSend.

From Huma Require Import HumaDutNpcDeepLdIqForward.
Module NpcDeepLdIqFit.
Import NpcDeepLdIqCard NpcDeepLdIqOrigin.
Definition fit st:=forall m,fired st m ->
 NpcDeepLdState.busy st (addr st m)=false /\
 forall p,fired st p -> addr st m=addr st p -> m=p.
Lemma range st m:0<=addr st m<64.
Proof. unfold addr. rewrite cut_zero by lia. apply Z.mod_pos_bound;lia. Qed.
Lemma labeled q:0<=q<64 -> In q labels.
Proof. intros Q. unfold labels. rewrite in_map_iff. exists (Z.to_nat q). rewrite in_seq. split;lia. Qed.
Local Opaque labels.
Lemma legal_row st q:0<=q<64 -> LdOwnerUpdate.allocated st q=true ->
 NpcDeepLdState.busy st q=false -> In q (rows st).
Proof.
 intros Q A F. unfold rows. apply filter_In. split;[exact (labeled _ Q)|]. rewrite A,F;reflexivity.
Qed.
Lemma distinct st xs:fit st -> NoDup xs -> incl xs (sent st) -> NoDup (map (addr st) xs).
Proof.
 intros F D. induction D as [|m xs N D IH];intros I;[constructor|]. cbn [map]. constructor.
 - intros T. apply in_map_iff in T as (p&E&P).
   pose proof (proj2 (F p (proj1 (sent_iff _ _) (I p (or_intror P)))) m
     (proj1 (sent_iff _ _) (I m (or_introl eq_refl))) E) as X. subst p. contradiction.
 - apply IH. intros i K. apply I. now right.
Qed.
Lemma send_nodup st:NoDup (sent st).
Proof. apply NoDup_filter,seq_NoDup. Qed.
Local Opaque sent rows.
Theorem counted d st:observed d st -> fit st -> enough st.
Proof.
 intros H F. unfold enough. rewrite <- (length_map (addr st) (sent st)).
 apply NoDup_incl_length;[apply distinct;[exact F|apply send_nodup|apply incl_refl]|].
 intros q I. apply in_map_iff in I as (m&<-&P). apply sent_iff in P.
 apply legal_row;[apply range|apply (NpcDeepLdIqForward.push _ _ H _ P),range|exact (proj1 (F _ P))].
Qed.
Definition local (env:nat->State) (s:nat->IFF) j:=
 (forall u,(0<u<j)%nat -> fit (fst(s u))) /\ NpcDeepLdIqUnique.isolated s j.
Theorem reduce init env s j:DutTrace.legal init env s j ->
 local env s j -> NpcDeepLdIqCard.local env s j.
Proof.
 intros L [A B]. split;[|exact B]. intros u U.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ u L ltac:(lia))) as [d H].
 exact (counted _ _ H (A _ U)).
Qed.
Theorem fresh init env s j n:DutTrace.legal init env s j ->
 StqFastTypeQPlain.no_atomic s j -> local env s j -> NpcDeepPartGeneration.fresh s j n.
Proof. intros L N A. exact (NpcDeepLdIqCard.fresh _ _ _ _ _ L N (reduce _ _ _ _ L A)). Qed.
End NpcDeepLdIqFit.
