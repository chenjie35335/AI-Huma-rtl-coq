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
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqView HumaDutMatchFtqLatch
  HumaDutMatchFtqLogic HumaDutMatchFtqMask HumaDutMatchFtqEdge HumaDutStqPack HumaDutLoadCore.
Import MatchFtq MatchFtqBus MatchFtqMask MatchFtqEdge.
From Huma Require Import HumaDutMatchDiagTrace HumaDutStq.
Import StqPack LoadLogic MatchFtq.
From Huma Require Import HumaDutCsrIrq HumaDutRobDoneGrant HumaDutMatchFront HumaDutMatchF2B HumaDutMatchF2BMask HumaDutMatchF2BRead HumaDutMatchF2BEdge HumaDutMatchHold HumaDutMatchSource.
From Huma Require Import HumaDutIqCount HumaDutIqCountEdge HumaDutMatchDecodeBus.
From Huma Require Import HumaDutFifoHistory HumaDutWalkNextIqStep HumaDutWalkNextIqOrigin HumaDutWalkNextIqRead.
From Huma Require Import HumaDutSlots HumaDutWalkNextBareLive HumaDutReadRoute  HumaDutMatchFtqRead HumaDutMatchFtqOrigin HumaDutWalkNextBareTrace HumaDutWalkNextIqRoute.
From Huma Require Import HumaDutFrontCount HumaDutFrontCountEdge HumaDutMatchPipeEdge.
From Huma Require Import HumaDutPtabCount HumaDutPtabCountEdge HumaDutFrontFlow.
From Huma Require Import HumaDutFifoOrder HumaDutFrontBalance HumaDutPtabBound
 HumaDutPtabFlow HumaDutIqOccupied HumaDutFrontIq HumaDutFrontPacket.
From Huma Require Import HumaDutPipelineOrder HumaDutNpcDeepJalFaLaunch HumaDutNpcDeepJalFifoBase.
From Huma Require Import HumaDutFifoLive HumaDutFrontOrder.
Module FrontLive.
Import FrontOrder.
Import PipelineOrder.
Import MatchFront MatchDecodeBus.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF).
Let at_k := cycle s.
Section Iq.
Import IqCount.
Lemma IqLive a j u : DutTrace.legal init env s (S j) -> (0<a<S j)%nat ->
 push (at_k a)=true -> (forall k,(a<=k<S j)%nat -> powered (env k)=true /\ clear (at_k k)=false) ->
 IqOut s (S j) u -> (a<u)%nat -> exists k,(a<=k<S j)%nat /\ IqOut s k a.
Proof.
 refine (FifoLive.delivered 16 (DutTrace.legal init env s)
  (fun k=>read_ptr (at_k k)) (fun k=>write_ptr (at_k k)) (fun k=>size (at_k k))
  (WalkIqOrigin.producer s) (fun k=>powered (env k)) (fun k=>clear (at_k k))
  (fun k=>push (at_k k)) (fun k=>take (at_k k)) ltac:(lia)
  (DutEdge.previous init env s) (MatchPipeEdge.begin_reset init env s O) _ _
  (IqCountEdge.transition init env s) _ _ a j u).
 - intros k L. destruct (Frame.at_edge _ _ _ _ L) as [d H].
   pose proof (FrontBalance.sizes _ _ H) as (_&I&P).
   pose proof (proj2 (FrontBalance.capacity _ _ _ _ L)) as C.
   split;[change (0<=size (fst(s(S k)))<16);lia|exact (proj1 (IqOccupied.maintained _ _ _ _ L))].
 - intros k q. reflexivity.
 - intros k L. unfold take. rewrite !andb_true_iff,!negb_true_iff,Z.eqb_neq. intros [[_ A] B]. auto.
 - intros k L i I. destruct (proj2 (IqOccupied.maintained _ _ _ _ L) i I) as (z&B&X).
   exists z. exact (conj I X).
Qed.
End Iq.
Section Ptab.
Import PtabCount.
Lemma PtabLive a j u : DutTrace.legal init env s (S j) -> (0<a<S j)%nat ->
 push (at_k a)=true -> (forall k,(a<=k<S j)%nat -> powered (env k)=true /\ clear (at_k k)=false) ->
 PtabOut s (S j) u -> (a<u)%nat -> exists k,(a<=k<S j)%nat /\ PtabOut s k a.
Proof.
 refine (FifoLive.delivered 16 (DutTrace.legal init env s)
  (fun k=>read_ptr (at_k k)) (fun k=>write_ptr (at_k k)) (fun k=>size (at_k k))
  (PtabFlow.stored s) (fun k=>powered (env k)) (fun k=>clear (at_k k))
  (fun k=>push (at_k k)) (fun k=>take (at_k k)) ltac:(lia)
  (DutEdge.previous init env s) (MatchPipeEdge.begin_reset init env s O) _ _
  (PtabCountEdge.transition init env s) _ _ a j u).
 - intros k L. destruct (Frame.at_edge _ _ _ _ L) as [d H].
   pose proof (FrontBalance.sizes _ _ H) as (_&I&P).
   pose proof (PtabBound.capacity _ _ _ _ L) as C.
   split;[change (0<=size (fst(s(S k)))<16);lia|exact (proj1 (PtabFlow.maintained _ _ _ _ L))].
 - intros k q. reflexivity.
 - intros k L. apply PtabFlow.permits.
 - intros k L i I. destruct (proj2 (PtabFlow.maintained _ _ _ _ L) i I) as (z&B&X).
   exists z. exact (conj I X).
Qed.
End Ptab.
End Run.
End FrontLive.
