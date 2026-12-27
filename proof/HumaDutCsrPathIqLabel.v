From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutEdge.
Import LoadLogic.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutMatchDecodeBus HumaDutRobDoneEnqueue.

From Huma Require Import HumaDutSpecCheckpoint HumaDutWbRobRetained.

From Huma Require Import HumaDutCsrPathFreeChoice.
From Huma Require Import HumaDutCsrPathSnapEnable HumaDutStqFastTypeQBFireRoute
 HumaDutStqFastTypeQBTagReplay HumaDutStqFastTypeFlow.
From Huma Require Import HumaDutCsrPathSnapInvariant HumaDutStqFastTypeQBValid HumaDutRobDoneTally
 HumaDutStqFastTypeQBPositive HumaDutNpcDeepLifeGiven HumaDutNpcNextExpect.
From Huma Require Import HumaDutCsrPathSnapLaunch.
From Huma Require Import HumaDutStqFastTypeQBDSample HumaDutStqFastTypeQBLaneOrder HumaDutCsrPathIqVersionRestore HumaDutCsrPathIqChoice HumaDutCsrPathIqOnce HumaDutStqFastTypeQBDerived HumaDutStqFastTypeQBBirth HumaDutSpecCheckpoint.
Module CsrPathIqLabel.
Import CsrPathSnapInvariant StqFastTypeFlow StqFastTypeQBFireRoute MatchDecodeBus
 StqFastTypeQBDSample StqFastTypeQBTagReplay.
Lemma latched init env s a b r t:
 DutTrace.legal init env s a -> (b<8)%nat -> RobTally.offer (fst(s a)) b=true ->
 sampling env s a b r t ->
 sent (fst(s t)) b=true /\ rb (fst(s a)) b=db (fst(s t)) b /\
 dispatched (fst(s a)) b=StqFastTypeQBTagReplay.dec (fst(s t)) b.
Proof.
 intros L I. induction a as [|a IH];intros V (B&P&T&D&Hold&E);[lia|].
 destruct (StqFastTypeQBValid.offered_before _ _ _ _ _ L I V) as [R W].
 pose proof (DutEdge.previous _ _ _ _ L) as J.
 rewrite (latchR _ _ _ _ _ L I),(dispatch _ _ _ _ _ J I),(StqFastTypeQBTagReplay.rename _ _ _ _ _ L I),R.
 destruct (Nat.eq_dec t a) as [->|N].
 - rewrite T. split;[|auto]. exact (proj2 (andb_true_iff _ _) (conj (StqFastTypeQBFireRoute.fresh _ _ _ _ _ L I V T) T)).
 - rewrite (proj2 (Hold a ltac:(lia))) in W |- *. apply (IH J W).
   split;[lia|]. refine (conj P (conj T (conj D (conj _ E)))). intros x X. apply Hold;lia.
Qed.
Theorem owner init env s q a b r t:
 DutTrace.legal init env s q -> let k:=StqFastTypeQBBirth.label (fst(s q)) in
 0<k<32 -> StqFastTypeQBDerived.resolved s q r b k ->
 (a<q)%nat -> RobEnqueue.active (fst(s a)) b ->
 NpcDeepLifeGiven.branch (fst(s a)) b -> StqFastTypeQBPositive.ty (fst(s a)) b<>1 ->
 k=dispatched (fst(s a)) b -> sampling env s a b r t ->
 (forall u,(t<=u<q)%nat -> powered (env u)=true) ->
 CsrPathIqVersionRestore.saved env s q t (7-b)%nat.
Proof.
 intros L k K X A V Br Ty M S0 Run. pose proof (proj1 V) as I.
 pose proof (WbRobRetained.prefix _ _ _ _ a L ltac:(lia)) as La.
 destruct (latched _ _ _ _ _ _ _ La I (StqFastTypeQBLaneOrder.active_offer _ _ _ _ _ La V) S0) as (Sent&Y&Z).
 pose proof S0 as (B&P&_&D&_).
 assert (U:db (fst(s t)) b=2 \/ db (fst(s t)) b=4).
 { rewrite <-Y,(StqFastTypeQBPositive.view _ _ I).
   change (NpcNextExpect.control (StqFastTypeQBPositive.ty (fst(s a)) b)=true) in Br.
   unfold NpcNextExpect.control in Br. rewrite !orb_true_iff,!Z.eqb_eq in Br.
   destruct Br as [[C|C]|C];[right;rewrite C;reflexivity|contradiction|left;rewrite C;reflexivity]. }
 
 assert (Q:(Z.to_nat k<32)%nat) by lia.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ t L ltac:(lia))) as [g H].
 pose proof (CsrPathSnapLaunch.fire _ _ _ H I Sent U) as F. rewrite <-Z,<-M in F.
 assert (Locked:forall u,(t<=u<q)%nat -> enabled s (Z.to_nat k) u=true -> u=t /\
   CsrPathFreeChoice.selected (fst(s u)) (Z.to_nat k) (7-b)=true).
 { intros u G En. destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ u L ltac:(lia))) as [d O].
   destruct (CsrPathSnapEnable.granted _ _ O _ Q En) as (i&J&Sel).
   destruct (CsrPathIqChoice.source _ _ O _ _ Q J Sel) as [Send C]. rewrite Z2Nat.id in C by lia.
   destruct (CsrPathIqOnce.unique init env s q r b t u (7-i)%nat k L ltac:(lia) ltac:(lia) K X D Sent Send C)
    as [E G0]. split;[lia|]. replace (7-b)%nat with i by lia. exact Sel. }
 unfold CsrPathIqVersionRestore.saved. cbv zeta.
 split;[lia|]. split;[lia|]. refine (conj P (conj F (conj (proj2 (Locked t ltac:(lia) F)) _))).
 intros u G. unfold SpecCheckpoint.event. cbv zeta. rewrite (Run u ltac:(lia)).
 change (SpecCheckpoint.number (fst(s q))) with (Z.to_nat k).
 destruct (flag (fst(s u)) _) eqn:E;[pose proof (proj1 (Locked u ltac:(lia) E));lia|reflexivity].
Qed.
End CsrPathIqLabel.
