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
From Huma Require Import HumaDutNpcDeepLdState HumaDutNpcDeepLdWindow HumaDutNpcDeepPartGeneration
 HumaDutNpcDeepLifeAllocate.
Module NpcDeepLdControl.
Import NpcDeepLdWindow NpcDeepLdState WbRobRetained SqNextSensors.
Definition selected st q :=
 exists r, In r ports /\ LdOwnerLive.routes st r q /\
 StqWrite.flag_of st (issued r)=true /\ StqWrite.flag_of st (grant r)=true.
Definition valid (s:nat->IFF) j q :=
 forall m,(0<m<j)%nat -> selected (fst(s m)) q -> present s q m=true.
Definition local (s:nat->IFF) j :=
 forall q,0<=q<64 -> active s j q /\ valid s j q.
Theorem fresh init env s j n : DutTrace.legal init env s j -> local s j ->
 NpcDeepPartGeneration.fresh s j n.
Proof.
 intros L H m M _ _ _ st r q I R Y G Q T.
 destruct (H q Q) as [A B].
 destruct (generation _ _ _ _ _ _ _ L M Q A (B m M (ex_intro _ r (conj I (conj R (conj Y G))))) T)
   as (k&W&_&U).
 exists k. split;[exact (recent _ _ _ _ W)|intros p B0;apply U;lia].
Qed.
Theorem agreement init env s j m b l :
 DutTrace.legal init env s j -> local s j -> (m<j)%nat -> (b<8)%nat -> (l<16)%nat ->
 LdOwnerLive.agreement s m b l.
Proof.
 intros L H M B D. unfold LdOwnerLive.agreement. intros X _ r I V Y q R Q _ _ T.
 pose proof (NpcNextLife.live _ _ _ _ (prefix _ _ _ _ m L ltac:(lia)) X) as P.
 assert (M0:(0<m)%nat).
 { destruct m;[|lia]. destruct L as (x&i&o&u&_&_&_&_&_&A&_).
   discriminate (Retire.unique _ _ _ _ _ P A). }
 unfold SqNextSignals.violator in V. rewrite !andb_true_iff in V.
 destruct V as [[ZG _] _]. destruct (H q Q) as [A C].
 destruct (generation _ _ _ _ _ m _ L ltac:(lia) Q A
   (C m ltac:(lia) (ex_intro _ r (conj I (conj R ZG)))) (eq_trans T Y)) as (k&W&_&U).
 exists k. split;[exact (recent _ _ _ _ W)|].
 intros t K.
 assert (F:present s q (S t)=true) by (apply (proj2 (proj2 (proj2 W)));lia).
 pose proof (proj2 (powered _ _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia)) Q F)) as G.
 pose proof (NpcDeepLifeAllocate.enabled _ _ _ _ (prefix _ _ _ _ t L ltac:(lia))
   (conj G (proj1 (proj2 (A t ltac:(lia))) F))) as J.
 specialize (U t ltac:(lia)). rewrite <- (NpcNextLife.fire _ (8*l+b)%nat ltac:(lia)) in U.
 replace ((8*l+b) mod 8)%nat with b in U by
   (replace (8*l+b)%nat with (b+l*8)%nat by lia;rewrite Nat.mod_add by lia;rewrite Nat.mod_small by lia;lia).
 replace ((8*l+b)/8)%nat with l in U by
   (replace (8*l+b)%nat with (b+l*8)%nat by lia;rewrite Nat.div_add by lia;rewrite Nat.div_small by lia;lia).
 unfold SqNextGeneration.keep. now rewrite J,U.
Qed.
End NpcDeepLdControl.
