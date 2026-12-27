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
From Huma Require Import HumaDutNpcDeepJalFaLive HumaDutFrontLive HumaDutFetchOrder HumaDutPipelineMatch.
Module FetchMatch.
Import MatchFront NpcDeepJalFaCache FrontOrder FetchOrder.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF).
Lemma single v a t u : predicted s v a t -> predicted s v a u -> t=u.
Proof.
 intros (p&(_&r&_&_&_&P)&D) (q&(_&z&_&_&_&Q)&E).
 unfold PipelineOrder.delay in *. assert (p=q) by congruence. lia.
Qed.
Lemma full v b p :
 DutTrace.legal init env s v -> (0<b<=v)%nat -> PtabOut s b p ->
 exists t, fetched s v b t /\ FrontOrder.ptab_link s v b p.
Proof.
 intros L B Y. destruct b as [|b];[lia|].
 pose proof (WalkOrigin.prefix _ _ _ _ (S b) L (proj2 B)) as W.
 destruct (Frame.at_edge _ _ _ _ W) as [d H].
 pose proof (proj1 Y) as T. change (PtabCount.take (cycle s (S b))=true) in T.
 rewrite (PtabFlow.synchronized d (cycle s (S b)) H) in T.
 destruct (PtabFlow.head _ _ _ _ W T) as [q [Q Z]].
 pose proof (PtabHead _ _ _ _ _ W T Z) as R.
 assert (N:p=q).
 { destruct Y as [_ [[I A]|(I&A&M)]], R as [_ [[J C]|(J&C&K)]];congruence || lia. }
 subst q. assert (E:IqCount.size (cycle s (S b))<>0).
 { unfold IqCount.take in T. rewrite !andb_true_iff,!negb_true_iff,Z.eqb_neq in T. tauto. }
 destruct (IqOccupied.head _ _ _ _ W E) as (r&D&X).
 assert (J:pair s (S b) r p) by (split;[lia|exact (conj T (conj X Z))]).
 pose proof (proj1 (WalkIqOrigin.decode _ _ _ _ _ W X)) as M.
 destruct (delivered _ _ _ r (WalkOrigin.prefix _ _ _ _ r L ltac:(lia)) D
   (WalkIqLookup.valid _ _ _ _ _ W X)) as (f&G&U&V&_).
 destruct (NpcDeepJalFaOrder.producer _ _ _ _ (WalkOrigin.prefix _ _ _ _ f L ltac:(lia))
   (proj1 G) V) as (t&K&I&S0).
 exists t. split;[|split;[lia|exists r;exact J]].
 exists f. split;[|split;[lia|exact (conj V S0)]].
 exists r. split;[split;[lia|exists p;exact J]|].
 split;[lia|]. split;[exact (CacheOrder.produced s (S b) (WalkIqRead.head (cycle s (S b))) r X)|exact U].
Qed.
Theorem bound v a t u : DutTrace.legal init env s v ->
 fetched s v a t -> predicted s v a u -> (u<=t)%nat.
Proof.
 intros L F P. destruct (routes _ _ _ _ L) as [X Y].
 refine (PipelineMatch.le _ _ O v X Y _ (single v) a t u _).
 - intros b z w (B&A&D) K.
   destruct (NpcDeepJalFaLive.span _ _ _ _ _ _ L A) as (J&_&G).
   pose proof (NpcDeepJalFaLive.pushed _ _ _ _ _ _ L A) as I.
   destruct D as (q&(_&r&N&T&R&S0)&U).
   destruct (NpcDeepJalFaLaunch.pushed _ _ _ S0) as [C _].
   unfold PipelineOrder.delay in U. destruct b as [|b];[lia|].
   pose proof (WalkOrigin.prefix _ _ _ _ (S b) L (proj2 B)) as W.
   assert (H:forall m,(S(S z)<=m<S b)%nat -> MatchDecodeBus.powered (env m)=true /\
       PtabCount.clear (cycle s m)=false).
   { intros [|m] M;[lia|]. exact (conj (proj1 (G (S m) ltac:(lia))) (proj2 (G m ltac:(lia)))). }
   destruct (FrontLive.PtabLive _ _ _ (S(S z)) b q W ltac:(lia) I H
     (PtabHead _ _ _ _ _ W T S0) ltac:(lia)) as (k&M&O0).
   destruct (full v k _ L ltac:(lia) O0) as (x&D&Z).
   exists k,x. split;[lia|]. split;[exact D|exists (S(S z));split;[exact Z|reflexivity]].
 - split;[|exact (conj F P)]. exact (conj (Nat.le_0_l a)
     (proj2 (proj2 (proj1 (NpcDeepJalFaLive.span _ _ _ _ _ _ L F))))).
Qed.
End Trace.
End FetchMatch.
