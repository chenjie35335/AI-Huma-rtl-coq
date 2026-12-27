From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutStqWrite HumaDutEdge HumaDutLdOwnerPins HumaDutLdOwnerUpdate
 HumaDutExLoadAgPins HumaDutExLoadAgUpdate HumaDutExLoadArray.
Import StqWrite LdOwnerPins LdOwnerUpdate ExLoadAgPins ExLoadAgUpdate.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.

From Huma Require Import HumaDutPipelineLoadPaSelect HumaDutExLoadAgHistory.
From Huma Require Import HumaDutPipelineLoadPaStep HumaDutLdOwnerHistory.
From Huma Require Import HumaDutPipelineLoadPaHistory HumaDutNpcDeepLoadTlbBlocked
 HumaDutNpcDeepLdIqLsuBack HumaDutNpcDeepLdIqGuard HumaDutNpcDeepLdIqLifetime
 HumaDutNpcDeepLdIqUnique HumaDutNpcDeepLdArrival HumaDutWbRobRetained
 HumaDutNpcDeepLdIqLsuTlMux HumaDutExLoadMux HumaDutStqFastTypeQPlain HumaDutLdOwnerRead.
From Huma Require Import HumaDutNpcDeepStaTlbLdLive HumaDutNpcDeepStaTlbLdGate HumaDutNpcDeepStaTlbLdArray HumaDutNpcDeepStaTlbPins HumaDutBus
 HumaDutNpcDeepLdDistinct HumaDutNpcDeepLdWindow HumaDutNpcDeepLdState HumaDutNpcDeepLdKeep HumaDutNpcDeepLdIssue HumaDutCsrPathIqLoadPending
 HumaDutNpcDeepTagUnited HumaDutFrontRetired HumaDutWbRobNonzero HumaDutWbRobEnqueue HumaDutLdOwnerShift HumaDutFrame HumaDutWbRobEdge.
Module NpcDeepLoadTlbSession.
Import WbRobRetained NpcDeepLdWindow NpcDeepStaTlbLdGate NpcDeepStaTlbLdArray.
Lemma same init env s j k q h m n t l:
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 (k<=j)%nat -> 0<=q<64 -> LdOwnerHistory.latest s k q=Some (S h) ->
 LdOwnerRead.index (fst(s k)) q=Z.of_nat n ->
 WbRobNonzero.allocated_lane s j n h m -> (S h<t<j)%nat ->
 (14<=l<18)%nat -> sent (fst(s t)) l ->
 Bus.pick (fst(s t)) 7 (NpcDeepStaTlbPins.rob (lane l))=Z.of_nat n ->
 row (fst(s t)) l=q /\ LdOwnerHistory.latest s t q=Some (S h).
Proof.
 intros L N K Q A X [[_ [B Z]] _] T I V D.
 pose proof (prefix _ _ _ _ (S t) L ltac:(lia)) as P.
 destruct (NpcDeepStaTlbLdLive.active _ _ _ _ _ P ltac:(intros a b C;apply N;lia) ltac:(lia) I V) as (R&W&G).
 set (r:=row (fst(s t)) l) in *.
 assert (Y:LdOwnerRead.index (fst(s t)) r=Z.of_nat n) by congruence.
 assert (C:present s r t=true).
 { change (negb (NpcDeepLdKeep.state (fst(s t)) r=?0)=true). destruct G as [->| ->];reflexivity. }
 destruct (NpcDeepTagUnited.maintained _ _ _ _ L N (FrontRetired.pending _ _ _ _ L N)) as [Dr [_ Fs]].
 pose proof (NpcDeepLdIssue.maintained _ _ _ _ _ L R Dr Fs (CsrPathIqLoadPending.closes _ _ _ _ L N)) as Act.
 destruct (generation _ _ _ _ r t n L ltac:(lia) R Act C Y) as [u [F [_ U]]].
 pose proof (DutEdge.previous _ _ _ _ P) as Pt.
 assert (E:u=S h).
 { pose proof (proj1 F) as J. destruct (Nat.lt_trichotomy u (S h)) as [H|[H|H]];[|exact H|].
   - exact (False_rect _ (Bool.diff_true_false (eq_trans (eq_sym B) (U (S h) ltac:(lia))))).
   - pose proof (proj2 (allocation _ _ _ _ _ _ _ Pt R F Y)) as B0.
     exact (False_rect _ (Bool.diff_true_false (eq_trans (eq_sym B0) (Z u ltac:(lia))))). }
 subst u. pose proof (recent _ _ _ _ F) as Ft.
 destruct (NpcDeepLdDistinct.origin_of _ _ _ _ _ _ _ Pt R Ft Y) as (c&Hc&Ec&Gc).
 destruct (NpcDeepLdDistinct.origin_of _ _ _ _ _ _ _ (prefix _ _ _ _ k L K) Q A X) as (d&Hd&Ed&Gd).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S h) L ltac:(lia))) as [z H].
 pose proof (NpcDeepLdDistinct.inj _ _ _ LdOwnerShift.distinct Hc Hd (WbRobEnqueue.same _ _ _ _ _ H Ec Ed)) as Eq.
 subst d. split;congruence.
Qed.
End NpcDeepLoadTlbSession.
