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
Module NpcDeepLdIqGuard.
Definition vacancy st:=forall q,0<=q<64 -> LdOwnerUpdate.allocated st q=true -> NpcDeepLdState.busy st q=false.
Definition placement st:=forall m,fired st m -> (number st m<6)%nat ->
 let q:=addr st m in 0<=q<64 -> LdOwnerUpdate.allocated st q=true /\
 LdOwnerHistory.dispatched st q=LdOwnerOrigin.assigned st m.
Definition local (env:nat->State) (s:nat->IFF) j:=
 (forall u,(0<u<j)%nat -> vacancy (fst(s u)) /\ placement (fst(s u))) /\ NpcDeepLdIqUnique.isolated s j.

Theorem launched init env s j:DutTrace.legal init env s j -> local env s j ->
 forall t,(0<t<j)%nat -> forall q,0<=q<64 -> 
 forall k m,(0<k)%nat -> NpcDeepLdIqLifetime.attempt env s t q k m ->
 LdOwnerHistory.latest s t q=Some k /\ issued env s t q.
Proof.
 intros L [U B] t. induction t using lt_wf_ind. rename t0 into t. intros T q Q k m K V.
 pose proof (prefix _ _ _ _ t L ltac:(lia)) as Lt.
 pose proof (NpcDeepLdIqLifetime.held _ _ _ _ _ _ _ Lt K V) as J.
 destruct V as (D&F&E&[P _]&Y&_).
 destruct (U k ltac:(lia)) as [X Z0].
 specialize (Z0 m F P). cbv zeta in Z0. rewrite E in Z0.
 destruct (Z0 Q) as [R W]. specialize (X q Q R).
 assert (M:protected env s k t q).
 { intros i I G. destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ k L ltac:(lia))) as [d O].
   rewrite (NpcDeepLdIqUnique.one_slot _ _ _ _ O I (proj1 F) (eq_trans (eq_sym G) W)). exact J. }
 assert (C:forall a,(k<=a<t)%nat -> (k<a)%nat -> LdOwnerHistory.latest s a q=Some k ->
    ~request env s a q).
 { intros a A0 A1 Z1 Y0.
   destruct (NpcDeepLdIqOrigin.find _ _ _ _ _ (prefix _ _ _ _ a L ltac:(lia)) Y0) as (b&i&K0&V1).
   pose proof (proj1 (H a ltac:(lia) ltac:(lia) q Q b i K0 (NpcDeepLdIqLifetime.narrow _ _ _ _ _ _ V1))) as Z2.
   rewrite Z1 in Z2. injection Z2 as Z2. subst b.
   destruct V1 as (_&[I _]&_&G&_&Y1&_). unfold LdOwnerHistory.provenance in G. rewrite Z1 in G.
   destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ k L ltac:(lia))) as [d O].
   rewrite (NpcDeepLdIqUnique.one_slot _ _ _ _ O I (proj1 F) (eq_trans G W)) in Y1.
   pose proof (once _ _ _ _ _ _ (Nat.pred t) (Nat.pred a) Lt ltac:(lia) P Y Y1). lia. }
 assert (F0:quiet s q k=true).
 { unfold quiet. destruct (ExLoadAgUpdate.accepted (fst(s k)) q) eqn:G;[|reflexivity].
   pose proof (prefix _ _ _ _ k L ltac:(lia)) as Lk.
   pose proof (prior _ _ _ _ _ Lk Q K G) as I.
   destruct (NpcDeepLdIqOrigin.find _ _ _ _ _ Lk I) as (b&i&K0&V1).
   pose proof (proj2 (H k ltac:(lia) ltac:(lia) q Q b i K0 (NpcDeepLdIqLifetime.narrow _ _ _ _ _ _ V1))) as Z2.
   pose proof (proj1 (NpcDeepLdArmed.aligned _ _ _ _ _ Lk Q Z2)). congruence. }
 enough (G:forall a,(k<a<=t)%nat -> LdOwnerHistory.latest s a q=Some k /\ issued env s a q)
  by (apply G;lia).
 intros a. induction a using lt_wf_ind. intros Z1.
 assert (I:forall b,(k<b<a)%nat -> present s q b=true).
 { intros b P0. exact (proj1 (NpcDeepLdArmed.aligned _ _ _ _ _ (prefix _ _ _ _ b L ltac:(lia))
    Q (proj2 (H0 b ltac:(lia) ltac:(lia))))). }
 assert (N:forall b,(k<b<a)%nat -> pushed s q b=false).
 { intros b P0. destruct (pushed s q b) eqn:G;[|reflexivity].
   pose proof (proj1 (U b ltac:(lia)) q Q G) as G0. specialize (I b P0).
   unfold present in I. congruence. }
 assert (Z2:LdOwnerHistory.latest s a q=Some k).
 { apply LdOwnerHistory.most_recent. exact (conj (proj1 Z1) (conj R N)). }
 split;[exact Z2|]. exists k. split.
 - split;[lia|]. split;[exact F0|]. split;[exact R|]. intros b P0. split;[|apply N;lia].
   unfold quiet. destruct (ExLoadAgUpdate.accepted (fst(s b)) q) eqn:G;[|reflexivity].
   exfalso. apply (C b ltac:(lia) ltac:(lia) (proj1 (H0 b ltac:(lia) ltac:(lia)))).
   exact (prior _ _ _ _ _ (prefix _ _ _ _ b L ltac:(lia)) Q ltac:(lia) G).
 - split;[exact X|]. intros b P0. apply (safe _ _ _ _ _ _ _ (prefix _ _ _ _ a L ltac:(lia)) Q Z2).
   + intros i I0 G0 p P1. exact (M i I0 G0 p ltac:(lia)).
   + lia.
   + intros;apply I;lia.
Qed.
Theorem issued_once init env s j:DutTrace.legal init env s j -> local env s j ->
 forall t,(0<t<j)%nat -> forall q,0<=q<64 -> request env s t q ->
 forall k m,(0<k)%nat -> event env s t q k m ->
 LdOwnerHistory.latest s t q=Some k /\ issued env s t q.
Proof. intros L G t T q Q _ k m K A. exact (launched _ _ _ _ L G t T q Q k m K (NpcDeepLdIqLifetime.narrow _ _ _ _ _ _ A)). Qed.
Theorem reduce init env s j:DutTrace.legal init env s j ->
 local env s j -> NpcDeepLdIqLifetime.local env s j.
Proof.
 intros L U. split;[|exact (proj2 U)]. intros t T q Q A k m K V.
 pose proof (proj1 (issued_once _ _ _ _ L U t T q Q A k m K V)) as E.
 split;[exact E|]. apply LdOwnerHistory.most_recent in E as (D&R&_).
 exact (proj1 (proj1 U k ltac:(lia)) q Q R).
Qed.
Theorem fresh init env s j n:DutTrace.legal init env s j ->
 StqFastTypeQPlain.no_atomic s j -> local env s j -> NpcDeepPartGeneration.fresh s j n.
Proof. intros L N A. exact (NpcDeepLdIqLifetime.fresh _ _ _ _ _ L N (reduce _ _ _ _ L A)). Qed.
End NpcDeepLdIqGuard.
