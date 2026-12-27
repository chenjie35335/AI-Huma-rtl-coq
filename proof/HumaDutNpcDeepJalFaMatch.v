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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutLoadFetch HumaDutEdgeRetire.
From Huma Require Import HumaDutLoadCore HumaDutFetchLine HumaDutRobFlags HumaDutMemoryValid
  HumaDutCsrIrq HumaDutWalkBank2 HumaDutPriority HumaDutPc.
From Huma Require Import HumaDutFetchValid HumaDutWalkBank0 HumaDutWalkBank1.
From Huma Require Import HumaDutReadRoute HumaDutReadTree HumaDutArbBus.
Import LoadLogic.
From Huma Require Import HumaDutWalkNextBare HumaDutWalkNextBareIdle HumaDutStqWrite
  HumaDutPrfEdge HumaDutWalkNextBareMissMux HumaDutWalkNextBareMissStep HumaDutWalkNextBareMissTrace.
Import ArbBus StqWrite WalkMissMux.
From Huma Require Import HumaDutWalkNextBarePhase HumaDutWalkNextBareStop HumaDutWalkNextBareActive.
Import WalkPhase.
From Huma Require Import HumaDutStq HumaDutWalkNextBareLive HumaDutFaCount HumaDutFaFlow HumaDutIqCount HumaDutPtabCount HumaDutMatchDecodeBus.
From Huma Require Import HumaDutCacheLatch HumaDutCacheReply HumaDutCacheCount HumaDutMatchFront HumaDutMatchPipeEdge.
Import MatchFront.
From Huma Require Import HumaDutNpcDeepJalFaSlot HumaDutWalkNextIqOrigin HumaDutWalkNextIqLookup HumaDutWbRobRetained.
Import CacheCount.
From Huma Require Import HumaDutNpcDeepJalFaCache HumaDutNpcDeepJalFaOrigin HumaDutNpcDeepJalFaLaunch HumaDutNpcDeepJalFifoBase HumaDutPtabFlow.
Module NpcDeepJalFaMatch.
Import NpcDeepJalFaCache.
Definition aligned s r p:=
 forall f, (0<f<=r)%nat -> request s r=Some f -> FaCount.take (cycle s f)=true ->
 NpcDeepJalFaOrigin.source s f=Some (p-2)%nat.
Theorem paths init env s k r p:
 DutTrace.legal init env s k -> (0<r)%nat -> (0<p)%nat ->
 WalkIqOrigin.source s k=Some r -> PtabFlow.source s k=Some p ->
 exists f t, (0<f<=r /\ r<k)%nat /\ request s r=Some f /\ FaCount.take (cycle s f)=true /\
 p=S(S t) /\ FaCount.push (cycle s t)=true /\
 word (cycle s r) 160128=word (cycle s f) 160228 /\
 NpcDeepJalFifoBase.fetch (cycle s k)=word (cycle s t) 168277.
Proof.
 intros L R P O S0.
 pose proof (proj1 (WalkIqOrigin.decode _ _ _ _ _ L O)) as B.
 pose proof (WalkIqLookup.valid _ _ _ _ _ L O) as V.
 destruct (delivered _ _ _ r (WbRobRetained.prefix _ _ _ _ r L ltac:(lia)) R V) as (f&F&Q&T&D).
 destruct (NpcDeepJalFaLaunch.pc _ _ _ _ _ L P S0) as (t&J&A&E).
 exists f,t. split;[lia|]. exact (conj Q (conj T (conj J (conj A (conj D E))))).
Qed.
Theorem pc init env s k r p:
 DutTrace.legal init env s k -> (0<r)%nat -> (0<p)%nat ->
 WalkIqOrigin.source s k=Some r -> PtabFlow.source s k=Some p ->
 aligned s r p -> word (cycle s r) 160128=NpcDeepJalFifoBase.fetch (cycle s k).
Proof.
 intros L R P O S0 A. destruct (paths _ _ _ _ _ _ L R P O S0) as (f&t&F&Q&T&J&B&D&E).
 specialize (A f ltac:(lia) Q T). replace (p-2)%nat with t in A by lia.
 rewrite D,E. exact (NpcDeepJalFaOrigin.read _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ f L ltac:(lia)) A).
Qed.
End NpcDeepJalFaMatch.
