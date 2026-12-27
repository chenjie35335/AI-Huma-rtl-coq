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
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutNpcDeepLdAg HumaDutStateNextProducer.
From Huma Require Import HumaDutLdOwnerRead.
From Huma Require Import HumaDutNpcDeepLdIqLsuSpan HumaDutStqFastTypeQPlain HumaDutWbRobRetained
 HumaDutNpcDeepLdDistinct HumaDutCsrPathIqLoadPending HumaDutNpcDeepLdWindow HumaDutNpcDeepLdIssue
 HumaDutNpcDeepTagUnited HumaDutFrontRetired.
From Huma Require Import HumaDutNpcDeepLdIqLsuClean.
From Huma Require Import HumaDutRobDoneHistory HumaDutRobDonePhysical HumaDutPriority HumaDutEdge.
From Huma Require Import HumaDutCsrPathIqFault HumaDutRobDoneSpan.
From Huma Require Import HumaDutNpcDeepLdIqLsuRetire HumaDutNpcDeepLdIqLsuSpan
 HumaDutNpcDeepLdIqLsuStableData HumaDutNpcDeepLdIqLsuPriority HumaDutNpcDeepLdIqLsuWbp
 HumaDutNpcDeepLdIqLsuPick HumaDutNpcDeepLdKeep HumaDutNpcDeepLdIqLsuStable.
From Huma Require Import HumaDutNpcDeepLdIqLsuMux HumaDutNpcDeepLdIqLsuCapture HumaDutExLoadQueue HumaDutNpcDeepLdIqLsuDirect HumaDutNpcDeepLdFree.
Module NpcDeepLdIqLsuConsistent.
Import NpcDeepLdIqLsuClean NpcDeepLdIqLsuSpan NpcDeepLdIqLsuPriority WbRobRetained NpcDeepLdWindow StateNextProducer.
(* A duplicate is harmless if each active lane delivers the word selected by
   the response mux. This also handles non-bypassed lanes reading the bank. *)
Definition uniform st q:=forall r,In r (inputs st q) ->
 ExLoadQueue.response st r=NpcDeepLdIqLsuMux.result st q.
Lemma singleton st q:supported st q=true -> uniform st q.
Proof.
 unfold supported,uniform. destruct (inputs st q) as [|a [|b l]] eqn:E;[contradiction| |discriminate].
 intros A r [<-|[]]. unfold ExLoadQueue.response. rewrite A.
 symmetry. exact (chosen st q NpcDeepLdIqLsuDirect.portset _ E).
Qed.
Lemma selected d st q x:observed d st -> lane st q x -> NpcDeepLdKeep.state st q=9 ->
 uniform st q -> x=NpcDeepLdIqLsuMux.result st q.
Proof.
 intros H X B U. destruct (NpcDeepLdIqLsuPick.source _ _ _ _ H X B) as (r&I&T&F&->).
 apply U. apply filter_In. split;[exact I|unfold matches;rewrite T,F,Z.eqb_refl;reflexivity].
Qed.
Lemma same d st q x y : observed d st -> 0<=q<64 -> lane st q x -> lane st q y ->
 uniform st q -> x=y.
Proof.
 intros H Q X Y D. destruct (Z.eq_dec (NpcDeepLdKeep.state st q) 9) as [S0|S0].
 - exact (eq_trans (selected _ _ _ _ H X S0 D) (eq_sym (selected _ _ _ _ H Y S0 D))).
 - rewrite (NpcDeepLdIqLsuWbp.response _ _ _ _ H Q S0 X).
   symmetry. exact (NpcDeepLdIqLsuWbp.response _ _ _ _ H Q S0 Y).
Qed.
Lemma captured d st q z:
 observed d st -> 0<=q<64 -> lane st q z -> NpcDeepLdFree.deferred st q=true ->
 uniform st q -> NpcDeepLdIqLsuCapture.stored st q=z.
Proof.
 intros H Q Z D U. destruct (Z.eq_dec (NpcDeepLdKeep.state st q) 9) as [B|B].
 - pose proof (selected _ _ _ _ H Z B U) as A.
   destruct (NpcDeepLdIqLsuPick.source _ _ _ _ H Z B) as (r&I&T&F&_).
   assert (M:matches st q r=true) by (unfold matches;rewrite T,F,Z.eqb_refl;reflexivity).
   unfold NpcDeepLdIqLsuCapture.stored. rewrite D. cbn [andb].
   rewrite (matched_word _ _ _ _ H Q I M),(NpcDeepLdIqLsuMux.delivered _ _ _ H Q). symmetry. exact A.
 - exact (exact_data _ _ _ _ H Q Z D (quiet _ _ _ H Q B)).
Qed.
Definition permitted st n :=
 forall q,0<=q<64 -> NpcDeepLdAg.sent st q=true ->
 LdOwnerRead.index st q=Z.of_nat n -> NpcDeepLdKeep.state st q=9 -> uniform st q.
Lemma agrees init env s h j i n a p v z :
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> (j<h)%nat ->
 Priority.event (env j) (env (S j)) (fst(s j)) i ->
 flag (fst(s j)) 89879=false \/ (S i<RobSpan.count (fst(s j)))%nat ->
 n=RobPhysical.index (fst(s j)) i -> RobHistory.continuous env s a j n ->
 (a<p<j)%nat -> mem_result (fst(s p)) n v z -> permitted (fst(s p)) n ->
 forall u y,(p<=u<h)%nat -> unallocated s p u n -> mem_result (fst(s u)) n v y -> y=z.
Proof.
 intros L N J E W X A T M D u y U G M'.
 pose proof (prefix _ _ _ _ (S j) L J) as K.
 assert (Nj:StqFastTypeQPlain.no_atomic s (S j)) by (intros t b R;apply N;lia).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ p L ltac:(lia))) as [d H].
 destruct (written _ _ _ _ p _ _ _ L N ltac:(lia) M) as (P&r&Q&I&S0&_).
 pose proof (proj1 (andb_prop _ _ S0)) as R.
 assert (B:uniform (fst(s p)) r).
 { destruct (Z.eq_dec (NpcDeepLdKeep.state (fst(s p)) r) 9) as [Z|Z];[exact (D r Q S0 I Z)|exact (singleton _ _ (quiet _ _ _ H Q Z))]. }
 destruct (Nat.eq_dec p u) as [<-|Ne].
 - exact (same _ _ _ _ _ H Q
    (proj2 (recover _ _ _ _ p _ _ _ _ L N ltac:(lia) M' Q R I))
    (proj2 (recover _ _ _ _ p _ _ _ _ L N ltac:(lia) M Q R I)) B).
 - destruct (NpcDeepLdIqLsuStableData.repeated _ _ _ _ p u _ _ _ _ L N ltac:(lia) G M M') as
      (q&Q'&Span&Z&Y&Df&F&_&_&_&Result).
   destruct (proj1 Span p ltac:(lia)) as (Pr&Ip&_).
   assert (Nu:StqFastTypeQPlain.no_atomic s p) by (intros t b Y0;apply N;lia).
   pose proof (prefix _ _ _ _ p L ltac:(lia)) as Kp.
   destruct (NpcDeepTagUnited.maintained _ _ _ _ Kp Nu (FrontRetired.pending _ _ _ _ Kp Nu)) as [Dr [_ Fs]].
   assert (Act:forall b,0<=b<64 -> active s p b).
   { intros b Qb. exact (NpcDeepLdIssue.maintained _ _ _ _ _ Kp Qb Dr Fs (CsrPathIqLoadPending.closes _ _ _ _ Kp Nu)). }
   pose proof (NpcDeepLdDistinct.exclusive _ _ _ p q r n (prefix _ _ _ _ (S p) L ltac:(lia)) P Q'
     (Act _ Q') Pr Ip Q (Act _ Q) R I) as Eq. subst r.
   assert (Uj:(u<j)%nat).
   { destruct (Nat.lt_ge_cases u j);[assumption|].
     destruct (proj1 Span j ltac:(lia)) as (Pj&Tj&_).
     pose proof (CsrPathIqLoadPending.pending _ _ _ _ _ _ K (fun t b R=>Nj t b ltac:(lia)) ltac:(lia) Q' Pj Tj) as [_ [_ NZ]].
     destruct (RobPhysical.event _ _ _ _ _ K E) as [_ [_ [_ PJ]]].
     destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ K)) as [e HK].
     pose proof (proj1 (CsrPathIqFault.clean _ _ HK i
       (proj1 (proj2 (RobSpan.spec _ _ HK) i) (proj2 (proj2 E))) W)) as Irq.
     exfalso. apply NZ. rewrite X. exact (proj2 (proj2 (PJ i (Nat.le_refl i))) Irq). }
   destruct (proj1 Span u ltac:(lia)) as (Pu&Tu&_).
   pose proof (NpcDeepLdIqLsuRetire.replay _ _ _ _ _ _ _ u _ _ _ K Nj E W X A ltac:(lia) M' Q' Pu Tu F) as V.
   destruct (Result V) as [St [Res _]].
   destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ u L ltac:(lia))) as [e Hu].
   rewrite (NpcDeepLdIqLsuWbp.response _ _ _ _ Hu Q' ltac:(lia) Y),Res.
   exact (captured _ _ _ _ H Q' Z Df B).
Qed.
Theorem stable init env s h j i n a p v z b k r :
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> (j<h)%nat ->
 Priority.event (env j) (env (S j)) (fst(s j)) i ->
 flag (fst(s j)) 89879=false \/ (S i<RobSpan.count (fst(s j)))%nat ->
 n=RobPhysical.index (fst(s j)) i -> RobHistory.continuous env s a j n ->
 (a<p<j)%nat -> mem_result (fst(s p)) n v z -> permitted (fst(s p)) n ->
 (b<=p<k /\ r<=h)%nat -> NpcDeepLdIqLsuStable.stable s b k v r.
Proof.
 intros L N J E W X A T M D [B R]. apply NpcDeepLdIqLsuStable.early.
 exists p,n,z. split;[exact B|]. split;[exact M|]. intros u y U.
 exact (agrees _ _ _ _ _ _ _ _ _ _ _ L N J E W X A T M D u y ltac:(lia)).
Qed.
End NpcDeepLdIqLsuConsistent.
