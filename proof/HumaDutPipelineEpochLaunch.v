From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore.
Import Frame NativeStore.
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutEdge.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutNpcBankCheck HumaDutResultCheck.
From Huma Require Import HumaDutPipelineEpochPins HumaDutNpcDeepLdGate
 HumaDutPipelineWriteReq HumaDutNpcDeepLdIqLsuStage HumaDutReadRoute.
Import ReadZero LoadLogic NpcBankCheck PipelineEpochPins NpcDeepLdIqLsuStage PipelineWriteReq.
From Huma Require Import HumaDutPipelineEpochVector HumaDutPipelineEpochLogic HumaDutExLoadAgSelect
 HumaDutNpcDeepLdIqLsuMark HumaDutRobFlags HumaDutPipelineEpochStep HumaDutStqFastTypeQBHeldFeedback
 HumaDutNpcDeepLdIqLsuPairs HumaDutNpcDeepLdIqRpIssued HumaDutPipelineWriteContest
 HumaDutStqFastTypeQPlain.
Module PipelineEpochLaunch.
Import PipelineEpochVector PipelineEpochLogic.
Definition hit st q i:=(pick st 1 (v (line1 i))=?1) && (pick st 6 (entry (line1 i))=?q).
Definition sent st i:=flag st (id (req i)).
Lemma lane d st q i: observed d st -> 0<=q<64 -> (14<=i<18)%nat ->
 lane_b (ResultCheck.cache mask) q i=true ->
 rd d st (id (tgt q i))=value 1 (Z.b2z (hit st q i)).
Proof.
 intros H Q I B. destruct (andb_prop _ _ B) as [C T].
 destruct (NpcDeepLdIqLsuStage.verified i I) as (_&_&_&_&V&_).
 assert (P:proper 6 (entry (line1 i))).
 { assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;
   vm_compute;repeat constructor;discriminate. }
 apply (logical _ _ H _ _ _ _ _ (drive_ok _ _ _ _ T) (RobFlags.bit_at _ _ H _ V)).
 pose proof (drive_ok _ _ _ _ C) as D.
 destruct (good_tap _ _ H 6 _ ltac:(lia) P) as [N X].
 destruct (q=?0) eqn:F.
 - apply Z.eqb_eq in F;subst q. apply (compute _ _ H _ _ _ _ _ _ D).
   unfold ev,RV.resize,RV.cast;cbn [evalExpr];unfold ev in X;rewrite X.
   set (u:=pick st 6 (entry (line1 i))) in *.
   change (value 1 (Z.land ((Z.b2z ((u mod 2^6) =? 0) mod 2) mod 2) 1) = value 1 (Z.b2z (u =? 0))).
   rewrite (Z.mod_small _ _ N). destruct (u=?0);reflexivity.
 - exact (ExLoadAgSelect.equal _ _ H (NpcDeepLdIqLsuMark.pin (cmp q i)) 6 _ _ _ q D
    (conj N X) ltac:(split;[lia|reflexivity])).
Qed.
Lemma evaluate d st q:observed d st -> 0<=q<64 ->
 PipelineEpochStep.launch st q=negb (flag st (id (dead q))) && any (both (hit st q) (sent st)).
Proof.
 intros H Q. pose proof (proj1 (forallb_forall _ _) PipelineEpochVector.checked (Z.to_nat q) ltac:(apply in_seq;lia)) as X.
 unfold test in X. rewrite Z2Nat.id in X by lia. cbv zeta in X.
 destruct (andb_prop _ _ X) as [X1 L]. destruct (andb_prop _ _ X1) as [X2 F].
 destruct (andb_prop _ _ X2) as [X3 M]. destruct (andb_prop _ _ X3) as [A B].
 destruct (NpcDeepLdGate.valid _ Q) as (_&_&_&_&_&_&_&_&_&_&_&_&_&D&_).
 assert (Y:rd d st (id (r q 0%nat))=value 1 (Z.b2z (negb (flag st (id (dead q)))))).
 { apply (compute _ _ H _ _ _ _ _ _ (drive_ok _ _ _ _ A)).
   pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ D)) as U.
   unfold ev,op,node,RV.resize,RV.cast;cbn [evalExpr]. unfold dead. unfold rd in U. rewrite U.
   destruct (flag st _);reflexivity. }
 apply (ReadRoute.bit_value d st (id (fire q))). apply (logical _ _ H _ _ _ _ _ (drive_ok _ _ _ _ F) Y).
 apply (reduce4 d st H _ _ _ _ _ _ (drive_ok _ _ _ _ M) (drive_ok _ _ _ _ B)).
 - apply packed. intros i I. apply (lane _ _ _ _ H Q I). apply (proj1 (forallb_forall _ _) L);apply in_seq;lia.
 - apply packed. intros i I. destruct (PipelineWriteReq.checked _ I) as (_&_&_&_&_&_&_&_&_&_&_&W&_).
   exact (tap_bit _ _ H _ _ _ W).
Qed.
Lemma unflushed d st q:observed d st -> 0<=q<64 -> PipelineEpochStep.launch st q=true ->
 flag st (id (dead q))=false.
Proof. intros H Q. rewrite (evaluate _ _ _ H Q). intro E. exact (proj1 (negb_true_iff _) (proj1 (andb_prop _ _ E))). Qed.
Lemma exists4 a:any a=true <-> exists i,(14<=i<18)%nat /\ a i=true.
Proof.
 unfold any. rewrite !orb_true_iff. split.
 - intros [[[A|A]|A]|A]; (eexists;split;[|exact A];lia).
 - intros (i&I&A). assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;auto.
Qed.
Theorem source d st q:observed d st -> 0<=q<64 -> PipelineEpochStep.launch st q=true ->
 exists i,(14<=i<18)%nat /\ pick st 1 (v (line1 i))=1 /\ pick st 6 (entry (line1 i))=q.
Proof.
 intros H Q. rewrite (evaluate _ _ _ H Q),andb_true_iff,exists4.
 intros (_&i&I&A). exists i. unfold both,hit in A. rewrite !andb_true_iff,!Z.eqb_eq in A. tauto.
Qed.
Theorem fired init env s j q i :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) ->
 0<=q<64 -> (14<=i<18)%nat -> PipelineWriteContest.claimed env s i q (S j) ->
 flag (fst(s j)) (id (gate (row i)))=true ->
 PipelineEpochStep.launch (fst(s j)) q=true.
Proof.
 intros L _ Q I (_&_&S0&V&A) _. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 unfold NpcDeepLdIqLsuPairs.address in A. rewrite (proj1 (registers _ _ _ _ _ L I)) in A.
 rewrite (NpcDeepLdIqLsuPairs.live _ _ _ _ _ L I) in V. unfold NpcDeepLdIqLsuPairs.index in V.
 rewrite A in V. destruct (andb_prop _ _ V) as [V1 V2].
 rewrite (evaluate _ _ _ H Q). unfold dead. rewrite (NpcDeepLdIqRpIssued.survives _ _ _ H Q V2).
 rewrite andb_true_l,exists4. exists i. split;[exact I|]. unfold both,hit. rewrite V1,A,Z.eqb_refl.
 destruct (PipelineWriteReq.checked _ I) as (_&_&_&_&_&_&_&_&_&C&W&Y&_).
 exact (proj2 (StqFastTypeQBHeldFeedback.high _ _ H _ _ _ C W Y S0)).
Qed.
End PipelineEpochLaunch.
