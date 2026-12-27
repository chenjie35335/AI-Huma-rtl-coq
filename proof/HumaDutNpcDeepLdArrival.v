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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPacket HumaDutRobDoneIssue
 HumaDutNpcNextHistory HumaDutNpcNextOrigin HumaDutNpcNextPort HumaDutNpcNextLife
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
From Huma Require Import HumaDutReadZero HumaDutExAluWinner HumaDutPrfEdge HumaDutPc.
From Huma Require Import HumaDutNpcDeepGate HumaDutNpcDeepRelay HumaDutExMulMask.
From Huma Require Import HumaDutNpcDeepPacket.
From Huma Require Import HumaDutNpcDeepPartWinner HumaDutNpcDeepJointOther HumaDutNpcNextLowTable HumaDutNpcNextGates
 HumaDutNpcNextOther HumaDutWbRob HumaDutWbRobSelect HumaDutWbRobLanes HumaDutWbRobLoadRows HumaDutWbRobLoadFire
 HumaDutWbRobRest HumaDutWbRobEdge HumaDutNpcDeepJointIsolation HumaDutNpcNextPending.
From Huma Require Import HumaDutNpcDeepPartLoad HumaDutExLoadMux HumaDutExLoadPaths
 HumaDutSqNextSignals HumaDutSqNextMonitors HumaDutLdOwnerLive HumaDutLdOwnerRead HumaDutLdOwnerUnique
 HumaDutLdOwnerHistory HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutSqNextDispatch HumaDutNpcNextDispatch
 HumaDutNpcNextExpect HumaDutNpcDeepJointSilent.
From Huma Require Import HumaDutExLoadArray HumaDutLdOwnerUpdate HumaDutNpcDeepLifeWindow
 HumaDutMatchDecodeBus HumaDutSqNextGeneration HumaDutPipelineOrigin HumaDutNpcDeepLdOrigin
 HumaDutExLoadAgHistory HumaDutExLoadAgUpdate HumaDutExLoadAgSelect HumaDutExLoadAgFinal HumaDutExLoadAgPath.
From Huma Require Import HumaDutNpcDeepLdGate HumaDutNpcDeepLdState HumaDutNpcDeepLdWindow
 HumaDutNpcDeepLdFlush HumaDutNpcDeepLdEval HumaDutLdOwnerPins HumaDutStq HumaDutStqUpdate HumaDutNpcBankCheck HumaDutResultCheck.
From Huma Require Import HumaDutNpcDeepLdCut HumaDutNpcDeepLdBrPush HumaDutWbRobEnqueue
 HumaDutStqFastTypeQBOr HumaDutStqFastTypeQBDispatch HumaDutStqFastTypeQBTrace HumaDutStqFastTypeQBGrantAt
 HumaDutNpcDeepTagMarked HumaDutNpcDeepMaskBase HumaDutNpcDeepLifeWait HumaDutRobDoneRecovery
 HumaDutRobDoneHistory HumaDutRobDoneOccupancy HumaDutRobDoneProgress.
From Huma Require Import HumaDutNpcDeepLdBrLive HumaDutNpcDeepLdBrControl HumaDutNpcDeepLdPolicy
 HumaDutNpcDeepLdFlow HumaDutNpcDeepLdBound HumaDutNpcDeepPartGeneration HumaDutStqFastTypeQPlain
 HumaDutRobDoneIndex HumaDutRobDonePhysical HumaDutRobDone HumaDutRobDoneSpan
 HumaDutWbRobCapture HumaDutWbRobExpected HumaDutWbRobTransition HumaDutWbRobGroup HumaDutWbRobClass
 HumaDutMatchDispatch HumaDutLdOwnerRank HumaDutLdOwnerOrigin HumaDutLdOwnerMatrixRead HumaDutLdOwnerShift.
From Huma Require Import HumaDutNpcDeepLdKeep HumaDutNpcDeepLdAg HumaDutNpcDeepLdControl
 HumaDutNpcDeepLdWrite HumaDutNpcDeepLdPacket HumaDutNpcDeepLdDefer.
From Huma Require Import HumaDutNpcDeepLdSample HumaDutNpcDeepLdLine HumaDutNpcDeepLdArmed HumaDutWbRobFall.
Module NpcDeepLdArrival.
Import NpcDeepLdSample NpcDeepLdWindow NpcDeepLdState NpcDeepLdArmed WbRobRetained.
(* A request is described at the 165-bit issue bus before the AG register.
   Only packets matching the most recent allocated ROB number and wrap bit
   can be observed. Requests to other generations are intentionally ignored. *)
Definition request env (s:nat->IFF) t q :=
 match t with
 | O=>False
 | S a=>DutTrace.signal (env a) reset_n_id 1 1 /\
   exists r,In r NpcDeepLdLine.ports /\ iqfire (fst(s a)) r=true /\ iqrow (fst(s a)) r=q /\
   iqtag (fst(s a)) r=LdOwnerHistory.provenance s t q
 end.
Definition unique env s j:=forall t,(0<t<j)%nat -> forall q,0<=q<64 ->
 request env s t q -> exists k,LdOwnerHistory.latest s t q=Some k /\
 busy (fst(s k)) q=false /\
 (forall a,(k<=a<t)%nat -> running env s q a) /\
 (forall a,(k<a<t)%nat -> ~request env s a q).
Lemma prior init env s t q:DutTrace.legal init env s t -> 0<=q<64 -> (0<t)%nat ->
 ExLoadAgUpdate.accepted (fst(s t)) q=true -> request env s t q.
Proof.
 destruct t as [|t];[lia|]. intros L Q _ A.
 destruct (origin _ _ _ _ _ L Q A) as (R&r&I&F&D&T&_).
 split;[exact R|]. exists r. rewrite <- (LdOwnerHistory.reconstructed _ _ _ _ _ L Q).
 exact (conj I (conj F (conj D T))).
Qed.
Lemma started init env s j k q:DutTrace.legal init env s j -> running env s q k -> (0<k)%nat.
Proof.
 destruct k;[|lia]. intros (a&b&c&d&_&_&_&_&_&Z0&_) [R _].
 discriminate (Retire.unique _ _ _ _ _ R Z0).
Qed.
Theorem launch init env s j : DutTrace.legal init env s j -> unique env s j ->
 forall t,(0<t<j)%nat -> forall q,0<=q<64 -> request env s t q -> issued env s t q.
Proof.
 intros L U t. induction t using lt_wf_ind. intros T q Q A.
 destruct (U _ T _ Q A) as (k&Y&B&R&N). apply LdOwnerHistory.most_recent in Y as (K&D&P).
 assert (W:(0<k)%nat) by (exact (started _ _ _ _ _ _ L (R k ltac:(lia)))).
 assert (F:quiet s q k=true).
 { unfold quiet. destruct (ExLoadAgUpdate.accepted (fst(s k)) q) eqn:E;[|reflexivity].
   pose proof (prefix _ _ _ _ k L ltac:(lia)) as Lk.
   destruct (aligned _ _ _ _ _ Lk Q (H k K ltac:(lia) q Q (prior _ _ _ _ _ Lk Q W E))) as [X _].
   congruence. }
 exists k. split;[|exact (conj B R)]. split;[exact K|]. split;[exact F|]. split;[exact D|].
 intros p G. split;[|exact (P _ G)]. unfold quiet.
 destruct (ExLoadAgUpdate.accepted (fst(s p)) q) eqn:E;[|reflexivity].
 exfalso. exact (N _ G (prior _ _ _ _ _ (prefix _ _ _ _ p L ltac:(lia)) Q ltac:(lia) E)).
Qed.
Definition local env s j:=unique env s j /\
 forall t,(0<t<j)%nat -> let st:=fst(s t) in forall q,0<=q<64 ->
 forall n,LdOwnerRead.index st q=Z.of_nat n -> present s q t=true ->
 pushed s q t=false -> WbRobTransition.clears s t n -> ~WbRobFall.int_hit st n.
Theorem reduce init env s j:DutTrace.legal init env s j ->
 local env s j -> NpcDeepLdDefer.local s j.
Proof.
 intros L [U B] t T st q Q. subst st. pose proof (prefix _ _ _ _ t L ltac:(lia)) as P.
 destruct (ExLoadAgUpdate.accepted (fst(s t)) q) eqn:E.
 - destruct (aligned _ _ _ _ _ P Q (launch _ _ _ _ L U t T _ Q (prior _ _ _ _ _ P Q (proj1 T) E))) as [X Y].
   split;[intros _;exact X|]. intros n I A D G. split;[exact (B _ T _ Q n I A D G)|contradiction].
 - split;[unfold NpcDeepLdFlow.occupied;rewrite E;discriminate|].
   intros n I A D G. exact (conj (B _ T _ Q n I A D G) (fun _=>eq_refl)).
Qed.
Theorem fresh init env s j n:DutTrace.legal init env s j ->
 StqFastTypeQPlain.no_atomic s j -> local env s j -> NpcDeepPartGeneration.fresh s j n.
Proof. intros L N A. exact (NpcDeepLdDefer.fresh _ _ _ _ _ L N (reduce _ _ _ _ L A)). Qed.
End NpcDeepLdArrival.
