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
Module FrontOrder.
Import PipelineOrder.
Import MatchFront MatchDecodeBus.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF).
Let at_k := cycle s.
Section Iq.
Import IqCount.
Definition IqOut := FifoOrder.out 16 (fun k=>read_ptr (at_k k)) (fun k=>size (at_k k))
 (WalkIqOrigin.producer s) (fun k=>push (at_k k)) (fun k=>take (at_k k)).
Lemma IqHead j t : DutTrace.legal init env s (S j) -> IqCount.take (at_k (S j))=true ->
 WalkIqOrigin.source s (S j)=Some t -> IqOut (S j) t.
Proof.
 intros L T U. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 
 split;[exact T|].
 unfold take in T. apply andb_true_iff in T as [_ E]. apply negb_true_iff in E. apply Z.eqb_neq in E.
 left. unfold FifoOrder.row. split.
 + pose proof (FrontBalance.sizes _ _ H) as (_&I&P). fold at_k in I,P. change (0<=size (at_k (S j))) in I. lia.
 + rewrite Z.add_0_r,Z.mod_small by exact (proj1 (PhysicalPc.get _ _ H 260608 4 866 45 ltac:(vm_compute;auto))). exact U.
Qed.
Lemma IqOrder a j t u : DutTrace.legal init env s (S j) -> (0<a<S j)%nat ->
 IqOut a t -> IqOut (S j) u -> (t<u)%nat.
Proof.
 refine (FifoOrder.chronological 16 (DutTrace.legal init env s)
  (fun k=>read_ptr (at_k k)) (fun k=>write_ptr (at_k k)) (fun k=>size (at_k k))
  (WalkIqOrigin.producer s) (fun k=>powered (env k)) (fun k=>clear (at_k k))
  (fun k=>push (at_k k)) (fun k=>take (at_k k)) ltac:(lia)
  (DutEdge.previous init env s) (MatchPipeEdge.begin_reset init env s O) _ _
  (IqCountEdge.transition init env s) _ a j t u).
 - intros k L. destruct (Frame.at_edge _ _ _ _ L) as [d H].
   pose proof (FrontBalance.sizes _ _ H) as (_&I&P).
   pose proof (proj2 (FrontBalance.capacity _ _ _ _ L)) as C.
   split;[change (0<=size (fst(s(S k)))<16);lia|exact (proj1 (IqOccupied.maintained _ _ _ _ L))].
 - intros k q. reflexivity.
 - intros k L. unfold take. rewrite !andb_true_iff,!negb_true_iff,Z.eqb_neq. intros [[_ A] B]. auto.
Qed.
End Iq.
Section Ptab.
Import PtabCount.
Definition PtabOut := FifoOrder.out 16 (fun k=>read_ptr (at_k k)) (fun k=>size (at_k k))
 (PtabFlow.stored s) (fun k=>push (at_k k)) (fun k=>take (at_k k)).
Lemma PtabHead j t : DutTrace.legal init env s (S j) -> IqCount.take (at_k (S j))=true ->
 PtabFlow.source s (S j)=Some t -> PtabOut (S j) t.
Proof.
 intros L T U. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 rewrite <- (PtabFlow.synchronized d (at_k (S j)) H) in T.
 split;[exact T|].
 unfold PtabFlow.source in U. cbv zeta in U. fold at_k in U.
 destruct (size (at_k (S j))=?0) eqn:E.
 - right. apply Z.eqb_eq in E. destruct (push (at_k (S j))) eqn:Y;[|discriminate].
   inversion U. auto.
 - apply Z.eqb_neq in E.
 left. unfold FifoOrder.row. split.
 + pose proof (FrontBalance.sizes _ _ H) as (_&I&P). fold at_k in I,P. change (0<=size (at_k (S j))) in P. lia.
 + rewrite Z.add_0_r,Z.mod_small by exact (proj1 (PhysicalPc.get _ _ H 268363 4 871 1100 ltac:(vm_compute;auto))). exact U.
Qed.
Lemma PtabOrder a j t u : DutTrace.legal init env s (S j) -> (0<a<S j)%nat ->
 PtabOut a t -> PtabOut (S j) u -> (t<u)%nat.
Proof.
 refine (FifoOrder.chronological 16 (DutTrace.legal init env s)
  (fun k=>read_ptr (at_k k)) (fun k=>write_ptr (at_k k)) (fun k=>size (at_k k))
  (PtabFlow.stored s) (fun k=>powered (env k)) (fun k=>clear (at_k k))
  (fun k=>push (at_k k)) (fun k=>take (at_k k)) ltac:(lia)
  (DutEdge.previous init env s) (MatchPipeEdge.begin_reset init env s O) _ _
  (PtabCountEdge.transition init env s) _ a j t u).
 - intros k L. destruct (Frame.at_edge _ _ _ _ L) as [d H].
   pose proof (FrontBalance.sizes _ _ H) as (_&I&P).
   pose proof (PtabBound.capacity _ _ _ _ L) as C.
   split;[change (0<=size (fst(s(S k)))<16);lia|exact (proj1 (PtabFlow.maintained _ _ _ _ L))].
 - intros k q. reflexivity.
 - intros k L. apply PtabFlow.permits.
Qed.
End Ptab.
Theorem paired v a b t u p q :
 DutTrace.legal init env s v -> (0<a /\ a<b<=v)%nat ->
 IqCount.take (at_k a)=true -> IqCount.take (at_k b)=true ->
 WalkIqOrigin.source s a=Some t -> WalkIqOrigin.source s b=Some u ->
 PtabFlow.source s a=Some p -> PtabFlow.source s b=Some q ->
 (t<u /\ p<q)%nat.
Proof.
 intros L B A D T U P Q. destruct a,b;try lia.
 pose proof (WalkOrigin.prefix _ _ _ _ (S a) L ltac:(lia)) as E.
 pose proof (WalkOrigin.prefix _ _ _ _ (S b) L ltac:(lia)) as F.
 split.
 - exact (IqOrder (S a) b _ _ F ltac:(lia) (IqHead _ _ E A T) (IqHead _ _ F D U)).
 - exact (PtabOrder (S a) b _ _ F ltac:(lia) (PtabHead _ _ E A P) (PtabHead _ _ F D Q)).
Qed.
Definition pair k t p := (0<k)%nat /\ IqCount.take (at_k k)=true /\
 WalkIqOrigin.source s k=Some t /\ PtabFlow.source s k=Some p.
Definition iq_link v a t := (a<=v)%nat /\ exists p,pair a t p.
Definition ptab_link v a p := (a<=v)%nat /\ exists t,pair a t p.
Lemma ordered_links v : DutTrace.legal init env s v ->
 ordered (iq_link v) /\ ordered (ptab_link v).
Proof.
 intro L. split.
 - intros a b t u R [_ [p (C&D&T&P)]] [B [q (F&G&U&Q)]].
   exact (proj1 (paired v a b t u p q L ltac:(lia) D G T U P Q)).
 - intros a b p q R [_ [t (C&D&T&P)]] [B [u (F&G&U&Q)]].
   exact (proj2 (paired v a b t u p q L ltac:(lia) D G T U P Q)).
Qed.
Theorem launches v : DutTrace.legal init env s v -> ordered (chain (ptab_link v) (delay 2)).
Proof. intro L. exact (compose _ _ (proj2 (ordered_links v L)) (fixed 2)). Qed.
Lemma unique v a b t u p q :
 DutTrace.legal init env s v -> (a<=v)%nat -> (b<=v)%nat ->
 pair a t p -> pair b u q -> t=u \/ p=q -> a=b /\ t=u /\ p=q.
Proof.
 intros L A B X Y H. destruct (ordered_links v L) as [I P].
 assert (R:a=b).
 { destruct H as [->| ->].
   - exact (once _ I a b u (conj A (ex_intro _ p X)) (conj B (ex_intro _ q Y))).
   - exact (once _ P a b q (conj A (ex_intro _ t X)) (conj B (ex_intro _ u Y))). }
 subst b. destruct X as (_&_&T&U),Y as (_&_&V&W). repeat split;congruence.
Qed.
Lemma linked j q h k t p : DutTrace.legal init env s j ->
 FrontPacket.path env s j q h k t p -> pair k t p.
Proof.
 intros L (T&K&_&_&A&_&Y&Z).
 destruct (Frame.at_edge _ _ _ _ (WalkOrigin.prefix _ _ _ _ k L ltac:(lia))) as [d H].
 split;[lia|]. exact (conj (FrontIq.taken _ _ H (FrontIq.issued _ _ _ _ A)) (conj Y Z)).
Qed.
Theorem launch_path j x h a t p :
 DutTrace.legal init env s j -> FrontPacket.path env s j x h a t p ->
 exists w, p=S(S w) /\ flag (at_k w) 158764=true /\
 NpcDeepJalFifoBase.fetch (at_k a)=word (at_k w) 168277 /\
 chain (ptab_link j) (delay 2) a w /\
 (forall b,chain (ptab_link j) (delay 2) b w -> b=a).
Proof.
 intros L X. pose proof (linked _ _ _ _ _ _ L X) as Y.
 destruct X as (_&B&Pos&_&_&_&_&P).
 destruct (NpcDeepJalFaLaunch.pc _ _ _ _ _ (WalkOrigin.prefix _ _ _ _ a L ltac:(lia)) Pos P)
   as (w&W&F&C).
 assert (R:chain (ptab_link j) (delay 2) a w).
 { exists p. split;[split;[lia|exists t;exact Y]|exact W]. }
 exists w. repeat split;try assumption.
 intros b D. exact (once _ (launches j L) b a w D R).
Qed.
Theorem same_packet v j j' x y h h' a b t u p q :
 DutTrace.legal init env s v -> (j<=v)%nat -> (j'<=v)%nat ->
 FrontPacket.path env s j x h a t p -> FrontPacket.path env s j' y h' b u q ->
 t=u \/ p=q -> a=b /\ t=u /\ p=q.
Proof.
 intros L J K X Y.
 pose proof (linked _ _ _ _ _ _ (WalkOrigin.prefix _ _ _ _ j L J) X) as A.
 pose proof (linked _ _ _ _ _ _ (WalkOrigin.prefix _ _ _ _ j' L K) Y) as B.
 destruct X as [_ [C _]], Y as [_ [D _]].
 exact (unique v a b t u p q L ltac:(lia) ltac:(lia) A B).
Qed.
End Run.
End FrontOrder.
