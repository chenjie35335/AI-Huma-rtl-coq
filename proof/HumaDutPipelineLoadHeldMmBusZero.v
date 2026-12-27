From Huma Require Import HumaDutResultCheck.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaNative HumaDutBus HumaDutPack HumaDutLdOwnerPins HumaDutExLoadAgPins
 HumaDutExLoadArray.
Import ReadZero Bus Pack LdOwnerPins ExLoadAgPins.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.
From Huma Require Import HumaDutNpcDeepLdWires HumaDutNpcDeepLdEval HumaDutNpcBankCheck.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutExLoadBank HumaDutReadBank HumaDutNpcDeepLdIqLsuResult.

From Huma Require Import HumaDutNpcDeepLdIqLsuDataPins HumaDutNpcDeepLdIqLsuDataGate HumaDutExLoadMux.
From Huma Require Import HumaDutNpcDeepLdIqLsuBank HumaDutNpcDeepLdEligible HumaDutPipelineLoadWordMux
 HumaDutGuard HumaDutLoadCore HumaDutNpcDeepLdKeep HumaDutLdOwnerRead.
From Huma Require Import HumaDutNpcDeepLdResponse HumaDutNpcDeepLdMask HumaDutNpcDeepLdWrite
 HumaDutNpcDeepLdIqLsuClean HumaDutPipelineLoadChannel HumaDutExLoadQueue
 HumaDutTrace HumaDutWbRobRetained HumaDutExLoadAgIssue HumaDutExLoadLast.
From Huma Require Import HumaDutNpcDeepLdIqS2Record HumaDutInput HumaDutRetire HumaDutMatchDecodeBus
 HumaDutExLoadResponse HumaDutReadRoute HumaDutPipelineLoadDevicePort HumaDutNpcDeepLdWindow HumaDutNpcDeepLdState.
From Huma Require Import HumaDutEdge HumaNative HumaDutSelect. 
Import LoadLogic ExLoadMux NpcDeepLdEval NpcBankCheck Select.
From Huma Require Import HumaDutPipelineLoadHeldMmGates HumaDutPipelineLoadHeldMmLatch
 HumaDutPipelineLoadHeldMmBusy HumaDutPipelineLoadHeldMmDone HumaDutPipelineLoadHeldMmClock HumaDutStore.
From Huma Require Import HumaDutPipelineLoadHeldMmHistory HumaDutCapture.
Import NativeStore NpcDeepLdIqS2Record.
From Huma Require Import HumaDutPipelineLoadHeldMmBusGate HumaDutPipelineLoadHeldMmBusId
 HumaDutPipelineLoadHeldMmBusCtl HumaDutPipelineLoadHeldMmBusRaw.
Module PipelineLoadHeldMmBusZero.
Import PipelineLoadHeldMmBusRaw PipelineLoadHeldMmBusId.
Lemma read init env s p:DutTrace.legal init env s (S p) ->
 (forall k,(0<k<p)%nat -> llcid (fst(s k))) ->
 let st:=fst(s(S p)) in flag st 194023=true -> flag st 271549=false -> word st 268488=0.
Proof.
 intros L IDs st Done Read.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (proj1 (PipelineLoadHeldMmBusGate.wires _ _ H) Done Read) as [Accepted View].
 pose proof (proj1 (PipelineLoadHeldMmGates.gates _ _ H) Done) as Busy.
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 destruct (Frame.at_edge _ _ _ _ K) as [g G].
 destruct (PipelineLoadHeldMmBusGate.wires _ _ G) as [_ [Take [Ready [Raw _]]]].
 destruct (PipelineLoadHeldMmGates.gates _ _ G) as [_ [_ Quiet]].
 destruct PipelineLoadHeldMmHistory.checked as [_ [B W]].
 destruct checked as [V [_ [_ [D _]]]].
 pose proof (transfer _ _ _ _ _ 1 L ltac:(lia) B) as X.
 pose proof (transfer _ _ _ _ _ 1 L ltac:(lia) W) as Y.
 pose proof (transfer _ _ _ _ _ 1 L ltac:(lia) V) as Z.
 pose proof (transfer _ _ _ _ _ 1 L ltac:(lia) PipelineLoadHeldMmBusCtl.checked) as U.
 assert (Wi:atwidth (ReadZero.L 268599 871 1336) 512) by (vm_compute;repeat constructor;discriminate).
 pose proof (step _ _ _ _ reg0 512 (node 268599) (word (fst(s p)) 268599) L ltac:(lia) D
    (fun h H0=>PhysicalPc.get _ _ H0 _ _ _ _ Wi)) as F.
 cbv [old fresh id reg0 PipelineLoadHeldMmBusCtl.areg PipelineLoadHeldMmHistory.mm271544
       PipelineLoadHeldMmHistory.mm271549 valid] in X,Y,Z,U,F.
 unfold st in Read|-*. unfold flag in Busy,Read,Accepted,View.
 rewrite F. rewrite X in Busy. rewrite Y in Read. rewrite U in Accepted. rewrite Z in View.
 destruct (MatchDecodeBus.powered (env p)) eqn:R;[|reflexivity].
 destruct (PipelineLoadHeldMmBusCtl.selected _ _ _ _ K Accepted) as [No Grant].
 destruct (PipelineLoadHeldMmBusy.selected _ _ _ _ K Busy) as [Bad|Sending];[congruence|].
 rewrite (proj2 (PipelineLoadHeldMmLatch.selected _ _ _ _ K R)),(Quiet Sending) in Read.
 pose proof (Raw View) as Now.
 destruct (handshake _ _ G) as [Receive Clear].
 destruct (flag (fst(s p)) 194941) eqn:E;[pose proof (proj2 (Receive eq_refl));congruence|].
 destruct Grant as [Wait|Request].
 - rewrite Clear,Now,(Ready Sending Wait Read). reflexivity.
 - pose proof (Take Request Read) as A.
   pose proof (PipelineLoadHeldMmHistory.positive _ _ _ _ K R) as P.
   destruct p as [|p];[lia|]. pose proof (apart _ _ _ _ K IDs A). congruence.
Qed.
Theorem held init env s p:DutTrace.legal init env s (S(S p)) ->
 (forall k,(0<k<Nat.pred p)%nat -> llcid (fst(s k))) ->
 flag (fst(s(S(S p)))) 268369=true -> flag (fst(s p)) 194014=false ->
 flag (fst(s p)) 271549=false -> word (fst(s p)) 268488=0.
Proof.
 intros L IDs H A W.
 pose proof (proj1 (PipelineLoadHeldMmClock.stages _ _ _ _ L H)) as S0.
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 pose proof (DutEdge.previous _ _ _ _ K) as M.
 destruct p as [|p].
 - pose proof (transfer _ _ _ _ _ 1 K ltac:(lia) (proj2 (proj2 (proj2 PipelineLoadHeldMmClock.checked)))) as T.
   pose proof (transfer _ _ _ _ _ 1 L ltac:(lia) (proj1 (proj2 PipelineLoadHeldMmClock.checked))) as U.
   cbv [old fresh id PipelineLoadHeldMmClock.mm271547 PipelineLoadHeldMmClock.mm268369] in T,U.
   unfold flag in H. rewrite U in H. destruct (MatchDecodeBus.powered (env 1%nat));[|discriminate].
   rewrite T in H. destruct (MatchDecodeBus.powered (env O)) eqn:E;[|discriminate].
   pose proof (PipelineLoadHeldMmHistory.positive _ _ _ _ M E). lia.
 - exact (read _ _ _ _ M IDs (PipelineLoadHeldMmDone.selected _ _ _ _ M S0 A) W).
Qed.
End PipelineLoadHeldMmBusZero.
