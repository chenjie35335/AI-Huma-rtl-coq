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
From Huma Require Import HumaDutFaCount HumaDutPipelineSlot HumaDutFrontOrder HumaDutCacheCount
 HumaDutNpcDeepJalFaCache HumaDutWalkNextIqLookup.
From Huma Require Import HumaDutCacheOrder HumaDutNpcDeepJalFaOrder HumaDutNpcDeepJalFaOrigin.
Module FetchOrder.
Import PipelineOrder MatchFront NpcDeepJalFaCache.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF).
Definition fetched v := chain (CacheOrder.request_path s v) (NpcDeepJalFaOrder.link s v).
Definition predicted v := chain (FrontOrder.ptab_link s v) (delay 2).
Lemma routes v : DutTrace.legal init env s v -> ordered (fetched v) /\ ordered (predicted v).
Proof.
 intro L. split;[|exact (FrontOrder.launches _ _ _ _ L)].
 exact (compose _ _ (CacheOrder.requests _ _ _ _ L) (NpcDeepJalFaOrder.ordered _ _ _ _ L)).
Qed.
Theorem origins v x h a r p :
 DutTrace.legal init env s v -> FrontPacket.path env s v x h a r p ->
 exists t u, fetched v a t /\ predicted v a u /\ p=S(S u) /\
 FaCount.push (cycle s t)=true /\ FaCount.push (cycle s u)=true /\
 word (cycle s r) 160128=word (cycle s t) 168277 /\
 NpcDeepJalFifoBase.fetch (cycle s a)=word (cycle s u) 168277.
Proof.
 intros L X.
 destruct (CacheOrder.issued _ _ _ _ _ _ _ _ _ L X) as (f&Q&T&D&A&_).
 destruct (FrontOrder.launch_path _ _ _ _ _ _ _ _ _ L X) as (u&P&H&C&B&_).
 destruct X as (R&K&_&_&_&_&Y&_).
 pose proof (WalkOrigin.prefix _ _ _ _ a L ltac:(lia)) as G.
 destruct (delivered _ _ _ r (WalkOrigin.prefix _ _ _ _ r L ltac:(lia)) (proj1 R)
   (WalkIqLookup.valid _ _ _ _ _ G Y)) as (g&J&Z&_).
 assert (f=g) by congruence. subst g.
 pose proof (WalkOrigin.prefix _ _ _ _ f L ltac:(lia)) as M.
 destruct (NpcDeepJalFaOrder.producer _ _ _ _ M (proj1 J) T) as (t&V&I&S0).
 exists t,u. split.
 - exists f. split;[exact A|]. split;[lia|exact (conj T S0)].
 - refine (conj B (conj P (conj I (conj H (conj _ C))))).
   exact (eq_trans D (NpcDeepJalFaOrigin.read _ _ _ _ _ M S0)).
Qed.
End Trace.
End FetchOrder.
