From Huma Require Import HumaDutEdge.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect.
Import Frame NativeStore Select.

From Huma Require Import HumaDutLoadCore.

From Huma Require Import HumaDutStq.
Import Stq.

From Huma Require Import HumaDutStqUpdate HumaDutStqWrite.
Import StqUpdate StqWrite.
From Huma Require Import HumaDutStqStaTrRows.
Import StqStaTrRows LoadLogic.
From Huma Require Import HumaDutWbRobMask HumaDutStqFastTypeQBPayloadPins HumaDutStqFastTypeQPendingCheck HumaDutStqFastTypeQBPayloadFault HumaDutStqStaTrMux.
From Huma Require Import HumaDutGuard.
From Huma Require Import HumaDutTrace HumaDutStqStaBare HumaDutStqStaResult HumaDutStqStaMode
 HumaDutReadRoute HumaDutStqFastTypeQBSingleMiss HumaDutBus HumaDutLoadAddress.
From Huma Require Import HumaDutNpcDeepStaTlbPeek HumaDutNpcDeepStaTlbOwner HumaDutNpcDeepStaTlbCompete
 HumaDutNpcDeepStaTlbPins HumaDutStqFastTypeQBTarget HumaDutStqFastTypeQIdentity HumaDutCsrIrq HumaDutReadZero.
From Huma Require Import HumaDutPipelineSyncSideFold HumaDutPipelineDrobSta HumaDutPipelineDrobStaAge HumaDutPipelineStqDirect
 HumaDutPipelineSyncSideRob HumaDutPipelineTrapStepPulse HumaDutPriority HumaDutSlots HumaDutCsrIrq
 HumaDutStqFastTypeQNoA HumaDutStqFastTypeQPlain HumaDutStqFastTypeQIdentity HumaDutSqNextControl
 HumaDutStqFastTypeQExact HumaDutStqFastTypeQBFRegister HumaDutWbRobGeneration HumaDutWbRobRetained
 HumaDutRobDonePhysical HumaDutPipelineDataDeniedPulse.
Module PipelineStaTag.
Import Bus PipelineStqDirect StqFastTypeQBPayloadFault.
Definition marked st n i :=
 (i<3)%nat /\ NpcDeepStaTlbCompete.request st i /\
 Bus.pick st 7 (NpcDeepStaTlbPins.rob (NpcDeepStaTlbOwner.lane_at i))=Z.of_nat n /\
 flag st (ReadZero.id (NpcDeepStaTlbOwner.fault i))=true.
Lemma quiet init env s k q n:DutTrace.legal init env s k -> 0<=q<64 ->
 StqFastTypeQIdentity.stored (fst(s k)) q=Z.of_nat n -> (forall i,~marked (fst(s k)) n i) ->
 miss (fst(s k)) q=false.
Proof.
 intros L Q Id A. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 refine (PipelineDrobSta.zero _ _ H _ Q _). intros i I V. apply not_true_iff_false. intro F.
 pose proof (proj2 (proj1 (NpcDeepStaTlbCompete.decoder _ _ (NpcDeepStaTlbCompete.port i) _ H Q
   ltac:(destruct i as [|[|[|i]]];[now left|now right;left|now right;right|lia])) V)) as R.
 assert (W:ReadZero.atwidth (NpcDeepStaTlbOwner.ok i) 1 /\ ReadZero.atwidth (NpcDeepStaTlbOwner.fault i) 1).
 { destruct i as [|[|[|i]]];[| | |lia];vm_compute;auto. }
 pose proof (ReadRoute.bit_value _ _ _ _ (CsrIrq.lor _ _ H _ _ _ _ _ _ _
   (NpcDeepStaTlbOwner.connected _ I) (tap_bit _ _ H _ _ _ (proj1 W)) (tap_bit _ _ H _ _ _ (proj2 W)))) as G.
 rewrite F,orb_true_r in G.
 apply (A i). split;[exact I|]. split;[exact G|]. split;[|exact F].
 rewrite (NpcDeepStaTlbPeek.tag _ _ _ _ _ L I).
 assert (R0:word (fst(s k)) (Stq.id (NpcDeepStaTlbPeek.slot i))=q) by (destruct i as [|[|[|i]]];[exact R|exact R|exact R|lia]).
 rewrite R0. exact Id.
Qed.
Lemma clean init env s j k n t m :
 DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j -> (n<128)%nat ->
 WbRobGeneration.origin env s j n t m -> (S t<k<j)%nat ->
 (forall h, (S t<h<k)%nat -> forall i,~marked (fst(s h)) n i) ->
 ~StqFastTypeQBFRegister.memory (fst(s k)) n.
Proof.
 intros L N B O K Quiet M.
 destruct (witness _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ k L ltac:(lia)) ltac:(lia) B M) as (q&Q&Z&A&F).
 destruct (age _ _ _ _ _ _ _ _ _ L (StqFastTypeQNoA.plain _ _ _ _ L N) B O K Q A Z) as (u&b&U&G).
 destruct G as (J&W&P).
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ u L ltac:(lia))) as [d H].
 assert (Alloc:SqNextControl.fresh (fst(s u)) q=true).
 { apply (proj2 (StqFastTypeQExact.every _ _ H _ Q)). exists b. split;[exact W|].
   intros l V. exact (StqFastTypeQExact.unique _ _ _ _ W V). }
 assert (Eq:forall h,(u<h<=k)%nat -> StqFastTypeQIdentity.stored (fst(s h)) q=Z.of_nat n).
 { intros h H0. remember (k-h)%nat as d0 eqn:D0. revert h D0 H0.
   induction d0 as [|d0 IH];intros h D0 H0.
   - replace h with k by lia. exact Z.
   - pose proof (IH (S h) ltac:(lia) ltac:(lia)) as Id.
     rewrite (StqFastTypeQIdentity.capture _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S h) L ltac:(lia)) Q),
       (proj2 (proj2 (P h ltac:(lia))) ltac:(lia)) in Id. exact Id. }
 assert (Clear:forall h,(u<h<=k)%nat -> fault (fst(s h)) q=false).
 { intros h [D T]. induction D as [|h D IH].
   - rewrite (proj1 (StqFastTypeQBPayloadFault.step _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S u) L ltac:(lia)) Q)).
     unfold set. rewrite Alloc. reflexivity.
   - assert (A0:miss (fst(s h)) q=false).
     { refine (quiet _ _ _ _ _ n (WbRobRetained.prefix _ _ _ _ h L ltac:(lia)) Q (Eq h ltac:(lia)) _).
       apply Quiet;lia. }
     rewrite (proj1 (StqFastTypeQBPayloadFault.step _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S h) L ltac:(lia)) Q)).
     unfold set. rewrite A0,(IH ltac:(lia)). destruct (SqNextControl.fresh (fst(s h)) q);reflexivity. }
 rewrite (Clear k ltac:(lia)) in F. discriminate.
Qed.

Theorem required init env s j n t m:
 DutTrace.legal init env s (S j) ->
 Priority.event (env j) (env(S j)) (fst(s j)) (Slots.slot (env(S j))) ->
 StqFastTypeQNoA.rv32im s j ->
 CsrIrq.synchronous (fst(s j))=true -> word (fst(s j)) 89888=16 ->
 n=RobPhysical.index (fst(s j)) (Slots.slot (env(S j))) ->
 WbRobGeneration.origin env s j n t m ->
 ~ (forall h,(S t<h<j)%nat -> forall i,~marked (fst(s h)) n i).
Proof.
 intros L E N Y G Eq O Safe. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (WbRobGeneration.held _ _ _ _ _ _ O) as (Time&B&_).
 assert (C:PipelineSyncSideFold.clean false (fst(s j)) n).
 { refine (PipelineSyncSideRob.window false _ _ _ _ _ _ _ P (StqFastTypeQNoA.plain _ _ _ _ P N) O _ _).
   - intros k K D. discriminate.
   - intros k K _. refine (clean _ _ _ _ _ _ _ _ P N B O K _).
     intros h H. apply Safe;lia. }
 rewrite Eq,(PipelineTrapStepPulse.first _ _ _ _ L E Y) in C.
 exact (PipelineSyncSideRob.excluded false _ _ _ _ P ltac:(lia) C G).
Qed.
End PipelineStaTag.
