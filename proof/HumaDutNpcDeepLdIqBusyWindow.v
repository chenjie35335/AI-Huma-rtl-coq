From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From Huma Require Import HumaDutPriority HumaDutEdge HumaDutStqFastTypeQNoA HumaDutRobDonePhysical.
From coqutil.Z Require Import BitOps.

#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutWbRob HumaDutWbRobNonzero.
From Huma Require Import HumaDutStqFastTypeQBHeldRelay HumaDutStqFastTypeQBHeldSelectAlu
 HumaDutPipelineDelivery HumaDutGprIqLayout.

From Huma Require Import HumaDutGprIqGrant.

From Huma Require Import HumaDutPipelineRegisterReference.
From Huma Require Import HumaDutEdge HumaDutRobDonePhysical.
From Huma Require Import HumaDutWbRobTransition HumaDutStqFastTypeQNoA.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBHeldSeedOnce
 HumaDutStqFastTypeQBHeldWideTime.
From Huma Require Import HumaDutNpcDeepLdIqWakeWindow HumaDutPipelinePending
 HumaDutStqFastTypeQBHeldTime HumaDutPipelineJoint.
From Huma Require Import HumaDutStqFastTypeQBWakeAnswer HumaDutPipelineRegisterWindow.
From Huma Require Import HumaDutNpcDeepLdIqAgLock HumaDutNpcDeepLdIqAgPressure
 HumaDutNpcDeepLdIqAgAnswer HumaDutAddMove HumaDutStqDataVersion HumaDutStqDataForward
 HumaDutWbRobRetained HumaDutNpcDeepLdIqWakeAccount.
From Huma Require Import HumaDutPipelineIqRead.
From Huma Require Import HumaDutRobDoneEnqueue HumaDutStqFastTypeQRank HumaDutStqFastTypeQOrigin
 HumaDutStqFastTypeAmoCause.
From Huma Require Import HumaDutPipelineHeldAge.
From Huma Require Import HumaDutPipelineHeldSource HumaDutLdEnable HumaDutGprOrigin HumaDutGprOriginMatch HumaDutNpcDeepLdIqWakeAccount.
From Huma Require Import HumaDutStqDataMerge HumaDutStqFastGate HumaDutStqFastTypeQBFwdRoute HumaDutStqFastTypeQBHeldLocked.
From Huma Require Import HumaDutPipelineWakeSurvive HumaDutNpcDeepLdIqVersion HumaDutStateNextLocal
 HumaDutCsrPathIqOperandMap HumaDutStqFastTypeQBWakeStart HumaDutPipelineCarryHistory.
Module NpcDeepLdIqBusyWindow.
Import WbRob WbRobNonzero WbRobTransition StqFastTypeQBHeldSelectAlu PipelineRegisterReference.
Definition current (s:nat->IFF) k :=
 forall i,(0<k)%nat -> RobEnqueue.active (fst(s k)) i ->
 StqFastTypeQRank.req (fst(s k)) i=true -> StqFastTypeQOrigin.kind (fst(s k)) i<>18.
Lemma extend init env s k :
 DutTrace.legal init env s (S k) -> StqFastTypeQNoA.rv32im s k ->
 current s k -> StqFastTypeQPlain.no_atomic s (S k).
Proof.
 intros L R C t i T. destruct (Nat.eq_dec t k) as [->|D];[apply C;lia|].
 exact (StqFastTypeQNoA.plain _ _ _ _ (DutEdge.previous _ _ _ _ L) R t i ltac:(lia)).
Qed.
Lemma dispatched init env s k :
 DutTrace.legal init env s (S k) ->
 (forall i,(0<k)%nat -> RobEnqueue.active (fst(s k)) i ->
   StqFastTypeQRank.req (fst(s k)) i=true -> StqFastTypeAmoCause.opcode s (Nat.pred k) i<>47) ->
 current s k.
Proof.
 intros L C i T B F G. destruct k as [|k];[lia|].
 exact (C i T B F (StqFastTypeQNoA.atom _ _ _ _ _ (DutEdge.previous _ _ _ _ L) (proj1 B) G)).
Qed.
Definition timed (s:nat->IFF) q a t :=
 forall i,(i=18 \/ i=20 \/ i=22 \/ i=25)%nat ->
 StqDataMerge.hit (fst(s q)) a (StqFastGate.feed i)=true ->
 ~StqFastTypeQBFwdRoute.priority (fst(s q)) i ->
 (S q<t)%nat /\ StqFastTypeQBHeldLocked.carried (fst(s(S q))) i.
Lemma restrict s q a t : NpcDeepLdIqAgPressure.locked s q a t -> timed s q a t.
Proof. intros C i I. exact (C i ltac:(lia)). Qed.
Lemma expand init env s k q a t :
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k ->
 (0<q<=k)%nat -> timed s q a t -> NpcDeepLdIqAgPressure.locked s q a t.
Proof.
 intros L N Q C i I H U.
 pose proof (NpcDeepLdIqAgLock.full init env s k q a L N Q
   (fun j J X Y=>proj2 (C j J X Y)) i I H U) as D.
 assert (B:i=16%nat \/ i=17%nat \/ i=18%nat \/ i=19%nat \/ i=20%nat \/ i=21%nat \/
   i=22%nat \/ i=23%nat \/ i=24%nat \/ i=25%nat \/ i=26%nat) by lia.
 repeat destruct B as [->|B];try (exact (False_rect _ D));try (eapply C;[lia|exact H|exact U]).
 subst i. exact (False_rect _ D).
Qed.
Definition control s q a t :=
 StqFastTypeQBHeldWideTime.pressure s q a t \/
 (timed s q a t /\
   (StqDataForward.fast (fst(s q)) a=true -> NpcDeepLdIqAgPressure.hit_port (fst(s q)) a)).
Definition answer s h a q :=
 StqFastTypeQBWakeAnswer.request s h a q \/ NpcDeepLdIqAgAnswer.request s h a q.
Definition stripped s h a q :=
 StqFastTypeQBWakeAnswer.stripped s h a q \/ NpcDeepLdIqAgAnswer.stripped s h a q.
Lemma discharge init env s k i t m h q r :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env(S k)) (fst(s k)) i ->
 StqFastTypeQPlain.no_atomic s (S k) ->
 allocated_lane s k (RobPhysical.index (fst(s k)) i) t m ->
 (S t<=h /\ h<q /\ q<k)%nat -> 0<r<32 ->
 let a:=snd (StqDataVersion.version (fst(s k)) k i r) in a<>0 ->
 stripped s h a q -> answer s h a q.
Proof.
 intros L E N A T R a Z G.
 pose proof (proj1 (RobPhysical.event _ _ _ _ _ L E)) as I.
 assert (Live:forall n,StqFastTypeQBWakeStart.owner s (S h) a n -> StateNextLocal.in_window (fst(s(S(S h)))) n).
 { intros n [[Res Eq] _]. exact (PipelineWakeSurvive.after init env s k i t m L E I N A (S h) n r ltac:(lia) R Res Eq). }
 destruct G as [D|D].
 - left. exact (StqFastTypeQBWakeAnswer.discharge _ _ _ _ Live D).
 - right. refine (NpcDeepLdIqAgAnswer.discharge _ _ _ _ Live _ D).
   exact (PipelineCarryHistory.held init env s k i t m h q r L N E I
     (NpcDeepLdIqVersion.generation _ _ _ _ _ _ _ L E I N A) T R Z).
Qed.
Lemma checked init env s k q t v :
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k ->
 (0<q<t /\ t<=k)%nat -> v<>0 -> StqFastTypeQBHeldTime.ready env s q k ->
 control s q v t -> StqFastTypeQBHeldWideTime.pressure s q v t.
Proof.
 intros L N T NZ R [X|[X G]];[exact X|].
 exact (NpcDeepLdIqAgLock.pressure init env s t q v (WbRobRetained.prefix _ _ _ _ t L ltac:(lia))
   (PipelineJoint.plain s k t N ltac:(lia)) ltac:(lia) NZ ltac:(intros u U;apply R;lia) (expand init env s k q v t L N ltac:(lia) X) G).
Qed.
Lemma response init env s k a h q v :
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k ->
 (0<a<=h /\ h<q<k)%nat -> 0<v<128 -> StqFastTypeQBHeldTime.ready env s a k ->
 answer s h v q -> NpcDeepLdIqWakeAccount.response s a v h q.
Proof.
 intros L N T V R A.
 pose proof (proj2 (PipelinePending.combined _ _ _ _ L N)) as C.
 destruct A as [X|X].
 - exact (StqFastTypeQBWakeAnswer.reduce init env s k a h q v L C T V R X).
 - exact (NpcDeepLdIqAgAnswer.reduce init env s k a h q v L C T V R X).
Qed.
Lemma bounds st k i x b :
 let v:=version st k i x b in (Nat.pred k<=fst v<=k)%nat.
Proof.
 destruct b;cbn [version];unfold StqDataVersion.rs2,AddMove.version;cbv zeta;
   destruct (_=?_);[cbn [fst];lia|pose proof (AddMove.bounded st k i (bitSlice x 20 25));lia|
    cbn [fst];lia|pose proof (AddMove.bounded st k i (bitSlice x 15 20));lia].
Qed.
Definition source_control s q a :=
 PipelineHeldAge.held s q a \/
 (NpcDeepLdIqAgLock.hold s q a /\
   (StqDataForward.fast (fst(s q)) a=true -> NpcDeepLdIqAgPressure.hit_port (fst(s q)) a)).
Lemma weaken s q a t : control s q a t -> source_control s q a.
Proof.
 intros [X|[X G]];[left|right;split;[|exact G]];intros j J H U;exact (proj2 (X j J H U)).
Qed.
Lemma source_checked init env s k q i x b :
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k ->
 DutTrace.signal (env k) reset_n_id 1 1 -> StqFastTypeQBHeldTime.ready env s q k ->
 (0<q /\ S q<k)%nat ->
 let v:=version (fst(s k)) k i x b in 0<snd v<128 ->
 source_control s q (snd v) -> StqFastTypeQBHeldWideTime.pressure s q (snd v) (fst v).
Proof.
 intros L N R P B v V W.
 pose proof (bounds (fst(s k)) k i x b) as F. change (Nat.pred k<=fst v<=k)%nat in F.
 assert (T:(q<fst v<=k)%nat) by lia.
 destruct W as [W|[W G]].
 - intros j J H U. pose proof (W j J H U) as C.
   split;[exact (PipelineHeldAge.retry_after init env s k q i x b j L N R P (proj2 B) T V (proj2 J) H U C)|exact C].
 - exact (checked init env s k q (fst v) (snd v) L N ltac:(lia) ltac:(lia) P
    (or_intror (conj (restrict _ _ _ _ (PipelineHeldAge.locked init env s k q i x b L N R P (proj2 B) T V (proj1 B) W)) G))).
Qed.
Definition condition s k i x t q b a :=
 current s k /\
 ((source_control s q a /\
   (StqFastTypeQBHeldSeedOnce.pending s q a \/ forall h,(S t<=h<q)%nat -> stripped s h a q)) \/
  (x=GprOriginMatch.insn (GprOrigin.source s k i) /\ LdEnable.trap (fst(s k))=false /\
    (x mod 128=51 \/ x mod 128=19 /\ b=false) /\ PipelineHeldSource.supplied s q t a)).
Lemma source init env s k i x t m u q b :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env(S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k ->
 allocated_lane s k (RobPhysical.index (fst(s k)) i) t m ->
 (u<6 /\ S q<k)%nat ->
 GprIqGrant.route s t m q (GprIqLayout.arg u) ->
 let v:=version (fst(s k)) k i x b in 0<snd v<128 ->
 condition s k i x t q b (snd v) ->
 StqFastTypeQPlain.no_atomic s (S k) /\
 StqFastTypeQBHeldWideTime.pressure s q (snd v) (fst v) /\
 (StqFastTypeQBHeldSeedOnce.pending s q (snd v) \/
  forall h,(S t<=h<q)%nat -> NpcDeepLdIqWakeAccount.response s (S t) (snd v) h q).
Proof.
 intros L E R A U G v V [N0 D].
 pose proof (extend _ _ _ _ L R N0) as N.
 assert (B:(S t<q)%nat) by (destruct G as (g&l&h&[T _]&_);lia).
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 pose proof (PipelineJoint.plain s (S k) k N ltac:(lia)) as Nk.
 pose proof (proj1 (proj2 (PipelineDelivery.resident _ _ _ _ _ _ _ L E R A))) as Run.
 assert (T:StqFastTypeQBHeldTime.ready env s (S t) k).
 { intros r D0. destruct (Run r D0) as [Z [F _]]. exact (conj Z F). }
 assert (Get:forall h,(S t<=h<q)%nat -> stripped s h (snd v) q -> answer s h (snd v) q).
 { pose (r:=CsrPathIqOperandMap.src x b).
   assert (B0:0<=r<32) by (destruct b;[exact (bitSlice_bounds 20 25 x)|exact (bitSlice_bounds 15 20 x)]).
   assert (W:v=(if r=?0 then (k,0) else StqDataVersion.version (fst(s k)) k i r)) by (destruct b;reflexivity).
   rewrite W in V|-*. destruct (r=?0) eqn:F;[cbn in V;lia|]. apply Z.eqb_neq in F.
   intros h H. exact (discharge init env s k i t m h q r L E N A ltac:(lia) ltac:(lia) ltac:(lia)). }
 split;[exact N|]. destruct D as [[W X]|[Eq [Tr [Op Req]]]].
 - split.
   + exact (source_checked init env s k q i x b K Nk (proj1 (proj2 E))
      ltac:(intros r Y0;apply T;lia) ltac:(lia) V W).
   + destruct X as [Old|New];[left;exact Old|right].
     intros h H. exact (response init env s k (S t) h q (snd v) K Nk ltac:(lia) V T (Get h H (New h H))).
 - subst x. split.
   + exact (PipelineHeldSource.pressure init env s k i t m u q b L E R Tr Op N A U G V Req).
   + right. intros h H.
     exact (response init env s k (S t) h q (snd v) K Nk ltac:(lia) V T (Get h H (or_intror (Req h H)))).
Qed.
Section Dispatch.
Variable prior:(nat->IFF)->nat->nat->nat->nat->Prop.
Hypothesis age:forall s p n u q,prior s p n u q->(0<q<p)%nat.
Definition requested (s:nat->IFF) k i x :=
 let n:=RobPhysical.index (fst(s k)) i in
 forall t m,allocated_lane s k n t m ->
 forall p,(S(S t)<=p<k)%nat -> clears s p n ->
 forall u,(u<6)%nat -> enabled (fst(s p)) (win u)=true -> rob_idx (fst(s p)) (win u)=Z.of_nat n ->
 forall q, prior s p n u q ->
 GprIqGrant.route s t m q (GprIqLayout.arg u) ->
 forall b,let v:=version (fst(s k)) k i x b in 0<snd v<128 ->
 condition s k i x t q b (snd v).

Theorem wake init env s k i x :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env(S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k ->
 requested s k i x -> PipelineIqRead.inputs prior s k i x.
Proof.
 intros L E R D t m A p P Cl u U En Y q Q G b v V.
 pose proof (age _ _ _ _ _ Q) as J.
 exact (source init env s k i x t m u q b L E R A ltac:(lia) G V (D t m A p P Cl u U En Y q Q G b V)).
Qed.
End Dispatch.
Definition inputs := requested StqFastTypeQBHeldRelay.prior.
Lemma immediate s k i x : PipelineRegisterWindow.inputs s k i x -> inputs s k i x.
Proof.
 intros D t m A p P Cl u U En Y q Q G b v V.
 destruct (D t m A p P Cl u U En Y q Q G b V) as [N [W Z]].
 split;[intros h J;apply (N k h);lia|left;exact (conj (weaken s q (snd v) (fst v) (or_introl W)) (or_introl Z))].
Qed.
Theorem reduce init env s k i x :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env(S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k ->
 inputs s k i x -> NpcDeepLdIqWakeWindow.inputs s k i x.
Proof. exact (wake StqFastTypeQBHeldRelay.prior (fun _ _ _ _ _ X=>proj1 X) init env s k i x). Qed.
End NpcDeepLdIqBusyWindow.
