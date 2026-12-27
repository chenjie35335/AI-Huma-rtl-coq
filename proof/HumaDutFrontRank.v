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
From Huma Require Import HumaDutFifoRank HumaDutFaCount HumaDutNpcDeepJalFaLife HumaDutNpcDeepJalFaOrder HumaDutNpcDeepJalFaShape HumaDutNpcDeepJalFaRows HumaDutNpcDeepJalFaPointers HumaDutNpcDeepJalFaOrigin HumaDutFrontOrder.
Module FrontRank.
Import FrontOrder.
Import PipelineOrder.
Import MatchFront MatchDecodeBus.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF).
Let at_k := cycle s.
Section Iq.
Import IqCount.
Definition IqPops := FifoRank.count (fun k=>take (at_k k)).
Let r := fun k=>read_ptr (at_k k).
Let c := fun k=>size (at_k k).
Let send := fun k=>push (at_k k).
Let row := FifoOrder.row 16 r c (WalkIqOrigin.producer s).
Let offered := FifoOrder.item 16 r c (WalkIqOrigin.producer s) send.
Lemma IqStep j i t : DutTrace.legal init env s (S j) -> (0<j)%nat -> row (S j) i t ->
 offered j (i+Z.b2z (take (at_k j))+(if clear (at_k j) then size (at_k j) else 0)) t.
Proof. intros L0 J Y.
 refine (FifoOrder.prior 16 (DutTrace.legal init env s)
  (fun k=>read_ptr (at_k k)) (fun k=>write_ptr (at_k k)) (fun k=>size (at_k k))
  (WalkIqOrigin.producer s) (fun k=>powered (env k)) (fun k=>clear (at_k k))
  (fun k=>push (at_k k)) (fun k=>take (at_k k)) ltac:(lia)
  (DutEdge.previous init env s) _ _
  (IqCountEdge.transition init env s) _ j L0 J i t Y).
 - intros k L. destruct (Frame.at_edge _ _ _ _ L) as [d H].
   pose proof (FrontBalance.sizes _ _ H) as (_&I&P).
   pose proof (proj2 (FrontBalance.capacity _ _ _ _ L)) as C.
   split;[change (0<=size (fst(s(S k)))<16);lia|exact (proj1 (IqOccupied.maintained _ _ _ _ L))].
 - intros k q. reflexivity.
 - intros k L. unfold take. rewrite !andb_true_iff,!negb_true_iff,Z.eqb_neq. intros [[_ A] B]. auto.
Qed.
Lemma IqEarlier b j t : DutTrace.legal init env s j ->
 (0<b /\ t<=b<=j)%nat ->
 (forall k,(b<=k<j)%nat -> clear (at_k k)=false) ->
 IqOut s j t -> offered b (IqPops j-IqPops b) t.
Proof.
 intros L B C [_ O0]. rewrite <- (Z.add_0_l (IqPops j)).
 refine (FifoRank.prior 16 r c (WalkIqOrigin.producer s) send (fun k=>take (at_k k)) b j t (proj2 B) _ 0 O0).
 intros k i K Y.
 pose proof (IqStep k i t (WalkOrigin.prefix _ _ _ _ (S k) L ltac:(lia)) ltac:(lia) Y) as T.
 rewrite (C k K),Z.add_0_r in T. exact T.
Qed.
End Iq.
Section Ptab.
Import PtabCount.
Definition PtabPops := FifoRank.count (fun k=>take (at_k k)).
Let r := fun k=>read_ptr (at_k k).
Let c := fun k=>size (at_k k).
Let send := fun k=>push (at_k k).
Let row := FifoOrder.row 16 r c (PtabFlow.stored s).
Let offered := FifoOrder.item 16 r c (PtabFlow.stored s) send.
Lemma PtabStep j i t : DutTrace.legal init env s (S j) -> (0<j)%nat -> row (S j) i t ->
 offered j (i+Z.b2z (take (at_k j))+(if clear (at_k j) then size (at_k j) else 0)) t.
Proof. intros L0 J Y.
 refine (FifoOrder.prior 16 (DutTrace.legal init env s)
  (fun k=>read_ptr (at_k k)) (fun k=>write_ptr (at_k k)) (fun k=>size (at_k k))
  (PtabFlow.stored s) (fun k=>powered (env k)) (fun k=>clear (at_k k))
  (fun k=>push (at_k k)) (fun k=>take (at_k k)) ltac:(lia)
  (DutEdge.previous init env s) _ _
  (PtabCountEdge.transition init env s) _ j L0 J i t Y).
 - intros k L. destruct (Frame.at_edge _ _ _ _ L) as [d H].
   pose proof (FrontBalance.sizes _ _ H) as (_&I&P).
   pose proof (PtabBound.capacity _ _ _ _ L) as C.
   split;[change (0<=size (fst(s(S k)))<16);lia|exact (proj1 (PtabFlow.maintained _ _ _ _ L))].
 - intros k q. reflexivity.
 - intros k L. apply PtabFlow.permits.
Qed.
Lemma PtabEarlier b j t : DutTrace.legal init env s j ->
 (0<b /\ t<=b<=j)%nat ->
 (forall k,(b<=k<j)%nat -> clear (at_k k)=false) ->
 PtabOut s j t -> offered b (PtabPops j-PtabPops b) t.
Proof.
 intros L B C [_ O0]. rewrite <- (Z.add_0_l (PtabPops j)).
 refine (FifoRank.prior 16 r c (PtabFlow.stored s) send (fun k=>take (at_k k)) b j t (proj2 B) _ 0 O0).
 intros k i K Y.
 pose proof (PtabStep k i t (WalkOrigin.prefix _ _ _ _ (S k) L ltac:(lia)) ltac:(lia) Y) as T.
 rewrite (C k K),Z.add_0_r in T. exact T.
Qed.
End Ptab.
Section Fa.
Import FaCount NpcDeepJalFaRows NpcDeepJalFaShape NpcDeepJalFaPointers.
Definition FaPops := FifoRank.count (fun k=>take (at_k k)).
Lemma position f t : DutTrace.legal init env s f -> (0<f)%nat ->
 take (at_k f)=true -> NpcDeepJalFaOrigin.source s f=Some t ->
 FaPops f-FaPops (S t)+1=size (at_k (S t)).
Proof.
 intros L F T X. destruct (NpcDeepJalFaLife.survives _ _ _ _ _ L F T X) as (B&_&_&C&_).
 destruct (NpcDeepJalFaOrder.out _ _ _ _ _ L F T X) as [_ D].
 assert (R:item s (S t) (0+FaPops f-FaPops (S t)) t).
 { refine (FifoRank.prior 16 (fun k=>rp (at_k k)) (fun k=>size (at_k k)) (NpcDeepJalFaOrigin.stored s)
   (fun k=>push (at_k k)) (fun k=>take (at_k k)) (S t) f t ltac:(lia) _ 0 D).
   intros k i K Y. pose proof (NpcDeepJalFaRows.prior _ _ _ k i t
    (WalkOrigin.prefix _ _ _ _ (S k) L ltac:(lia)) ltac:(lia) Y) as V.
   unfold removed in V. rewrite (proj2 (C k ltac:(lia))) in V. exact V. }
 rewrite Z.add_0_l in R. destruct R as [R|(_&_&E)];[|lia].
 destruct (NpcDeepJalFaLife.row_live _ _ _ _ (WalkOrigin.prefix _ _ _ _ (S t) L ltac:(lia)) _ _ R)
   as [(_&_&_&_&G&_)|M];[exact (G eq_refl)|lia].
Qed.
End Fa.
End Run.
End FrontRank.
