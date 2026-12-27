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
Module NpcDeepLdIqUnique.
Lemma one_slot d st i m: observed d st -> RobEnqueue.active st i -> RobEnqueue.active st m ->
 LdOwnerOrigin.assigned st i=LdOwnerOrigin.assigned st m -> i=m.
Proof.
 intros H A B E. apply (f_equal fst) in E.
 change (RobDispatch.index st i=RobDispatch.index st m) in E.
 destruct (Nat.lt_trichotomy i m) as [T|[T|T]];[|exact T|].
 - exfalso. apply (RobEnqueue.different_bank _ _ H _ _ A B T). congruence.
 - exfalso. apply (RobEnqueue.different_bank _ _ H _ _ B A T). congruence.
Qed.
Theorem exclusive init env s q t a k i m:
 DutTrace.legal init env s t -> (k<a<t)%nat ->
 LdOwnerHistory.latest s t q=Some k -> event env s t q k i -> event env s a q k m -> False.
Proof.
 intros L K Y (_&[A _]&_&E&[P _]&U&_) (_&[B _]&_&F&_&V&_).
 assert (Z0:LdOwnerHistory.latest s a q=Some k).
 { apply LdOwnerHistory.most_recent. apply LdOwnerHistory.most_recent in Y as (_&X&W).
   split;[lia|]. split;[exact X|]. intros;apply W;lia. }
 unfold LdOwnerHistory.provenance in E,F. rewrite Y in E. rewrite Z0 in F.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ k L ltac:(lia))) as [d H].
 pose proof (one_slot _ _ _ _ H A B (eq_trans E (eq_sym F))) as G. subst m.
 pose proof (once init env s t (Nat.pred k) (number (fst(s k)) i) (Nat.pred t) (Nat.pred a) L ltac:(lia) P U V) as Z1. lia.
Qed.
Definition aligned env s j:=forall t,(0<t<j)%nat -> forall q,0<=q<64 -> request env s t q ->
 forall k i,(0<k)%nat -> event env s t q k i ->
 LdOwnerHistory.latest s t q=Some k /\ NpcDeepLdState.busy (fst(s k)) q=false /\
 (forall a,(k<=a<t)%nat -> intact env s k i a).
Definition isolated (s:nat->IFF) j:=
 forall t,(0<t<j)%nat -> let st:=fst(s t) in forall q,0<=q<64 ->
 forall n,LdOwnerRead.index st q=Z.of_nat n -> present s q t=true ->
 pushed s q t=false -> WbRobTransition.clears s t n -> ~WbRobFall.int_hit st n.


Definition local env s j:=aligned env s j /\ isolated s j.
Theorem reduce init env s j:DutTrace.legal init env s j ->
 local env s j -> NpcDeepLdIntact.local env s j.
Proof.
 intros L [A B]. split;[|exact B]. intros t T q Q R.
 pose proof (prefix _ _ _ _ t L ltac:(lia)) as P.
 destruct (NpcDeepLdIqOrigin.find _ _ _ _ _ P R) as (k&i&K&V).
 destruct (A t T q Q R k i K V) as (Y&E&W).
 destruct V as (D&[G H]&U&X&V0). exists k. split;[exact Y|]. split;[exact E|]. split.
 - intros m M F. unfold LdOwnerHistory.provenance in X. rewrite Y in X.
   destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ k L ltac:(lia))) as [d J].
   rewrite <- (one_slot _ _ _ _ J G M (eq_trans X F)). exact W.
 - intros a Z0 R0. destruct (NpcDeepLdIqOrigin.find _ _ _ _ _ (prefix _ _ _ _ a L ltac:(lia)) R0) as (b&m&K0&V1).
   pose proof (proj1 (A a ltac:(lia) q Q R0 b m K0 V1)) as Z1.
   assert (Z2:LdOwnerHistory.latest s a q=Some k).
   { apply LdOwnerHistory.most_recent. apply LdOwnerHistory.most_recent in Y as (_&X0&W0).
     split;[lia|]. split;[exact X0|]. intros;apply W0;lia. }
   rewrite Z2 in Z1. injection Z1 as Z1. subst b.
   exact (exclusive _ _ _ _ _ _ _ _ _ P Z0 Y (conj D (conj (conj G H) (conj U (conj X V0)))) V1).
Qed.
Theorem fresh init env s j n:DutTrace.legal init env s j ->
 StqFastTypeQPlain.no_atomic s j -> local env s j -> NpcDeepPartGeneration.fresh s j n.
Proof. intros L N A. exact (NpcDeepLdIntact.fresh _ _ _ _ _ L N (reduce _ _ _ _ L A)). Qed.
End NpcDeepLdIqUnique.
