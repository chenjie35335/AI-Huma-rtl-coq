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
Module CacheOrder.
Import PipelineOrder MatchFront NpcDeepJalFaCache.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF).
Let st := cycle s.
Definition response v := PipelineSlot.output (fun k=>CacheCount.pending (st k))
 (fun k=>IqCount.push (st k)) (last s) v.
Lemma saved k t : last s k=Some t -> (t<k)%nat.
Proof.
 induction k as [|k IH];[discriminate|]. cbn [last].
 destruct (FaCount.take _);intro X;[injection X as <-|specialize (IH X)];lia.
Qed.
Lemma replies v : DutTrace.legal init env s v -> ordered (response v).
Proof.
 intro L. refine (PipelineSlot.chronological _ (fun k=>FaCount.take (st k)) _ _ _
  (fun k=>eq_refl) saved _).
 intros k B. pose proof (CacheCount.flow _ _ _ _ (WalkOrigin.prefix _ _ _ _ (S k) L ltac:(lia)) (proj1 B)) as F.
 cbv zeta in F. change (Z.b2z (IqCount.push (st k))+Z.b2z (CacheCount.pending (st (S k))) <=
 (if PtabCount.clear (st k) then 0 else Z.b2z (FaCount.take (st k))+Z.b2z (CacheCount.pending (st k)))) in F.
 destruct (IqCount.push (st k)),(CacheCount.pending (st (S k))),(FaCount.take (st k)),
   (CacheCount.pending (st k)),(PtabCount.clear (st k));cbn [Z.b2z] in F;lia.
Qed.
Lemma produced k q t : WalkIqOrigin.producer s k q=Some t -> IqCount.push (st t)=true.
Proof.
 induction k as [|k IH];[discriminate|]. cbn [WalkIqOrigin.producer].
 change (WalkIqStep.writes (WalkIqOrigin.cycle s k) q) with
 (IqCount.push (st k) && (q=?IqCount.write_ptr (st k))).
 destruct (_ && _) eqn:E;[intro X;injection X as <-;exact (proj1 (proj1 (andb_true_iff _ _) E))|exact IH].
Qed.
Definition request_path v := chain (FrontOrder.iq_link s v) (response v).
Theorem requests v : DutTrace.legal init env s v -> ordered (request_path v).
Proof.
 intro L. exact (compose _ _ (proj1 (FrontOrder.ordered_links _ _ _ _ L)) (replies v L)).
Qed.
Theorem issued v x h a t p : DutTrace.legal init env s v ->
 FrontPacket.path env s v x h a t p ->
 exists f,request s t=Some f /\ FaCount.take (st f)=true /\
 word (st t) 160128=word (st f) 160228 /\ request_path v a f /\
 (forall b,request_path v b f -> b=a).
Proof.
 intros L X. pose proof (FrontOrder.linked _ _ _ _ _ _ _ _ _ L X) as Y.
 destruct X as (B&A&_&_&_&_&T&_).
 pose proof (WalkOrigin.prefix _ _ _ _ a L ltac:(lia)) as La.
 destruct (delivered _ _ _ t (WalkOrigin.prefix _ _ _ _ t L ltac:(lia)) (proj1 B)
   (WalkIqLookup.valid _ _ _ _ _ La T)) as (f&D&R&F&W).
 assert (Q:request_path v a f).
 { exists t. split;[split;[lia|exists p;exact Y]|].
   split;[lia|]. split;[exact (produced a (WalkIqRead.head (st a)) t T)|exact R]. }
 exists f. refine (conj R (conj F (conj W (conj Q _)))).
 intros b H. exact (once _ (requests v L) b a f H Q).
Qed.
End Trace.
End CacheOrder.
