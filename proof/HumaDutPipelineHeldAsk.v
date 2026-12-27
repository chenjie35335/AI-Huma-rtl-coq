From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaDutReclaim.

From Huma Require Import HumaDutGprPositiveMask.

From Huma Require Import HumaDutStqFastTypeQBDMask HumaDutLoadCore HumaDutReadRoute HumaDutCsrIrq
 HumaDutArbKill.
Import LoadLogic ReadZero.
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutStore.
Import NativeStore.
From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutSelect.

From Huma Require Import HumaDutStqFastTypeQBWakePort HumaDutNpcDeepLdIqWakeBus
 HumaDutNpcDeepLdIqWakeMask.
From Huma Require Import HumaDutNpcDeepLdIqWakeAsk.
Module PipelineHeldAsk.
Import NpcDeepLdIqWakeBus NpcDeepLdIqWakeMask NpcDeepLdIqWakeAsk.
Lemma ask b d st l : observed d st -> (l<7)%nat -> flag st (id (request b l))=true ->
 let z:=word st (id (src b l)) in
 Z.testbit z (valid b)=true /\ Z.testbit z (busy b)=true /\ awakened st (StqWrite.cut z (tagoff b) 7)=false.
Proof.
 intros H L0 N z. pose proof (proj1 (forallb_forall _ _) (spec b) _ (proj2 (in_seq 7 0 l) ltac:(lia))) as P.
 unfold check in P. apply andb_true_iff in P as [P E]. apply andb_true_iff in P as [P D].
 apply andb_true_iff in P as [P C]. apply andb_true_iff in P as [A B].
 apply GprPositiveMask.width in A. apply StqFastTypeQBDMask.drives_ok in B,C,D,E.
 assert (S:0<=valid b<168 /\ 0<=busy b<168 /\ 0<=tagoff b /\ tagoff b+7<=168) by (unfold valid,busy,tagoff;destruct b;lia).
 assert (G:forall i n,0<=i -> 0<n -> i+n<=168 ->
   Select.good d st n (slice b l i n) (StqWrite.cut z i n)).
 { intros i n I W Q. apply (good_tap _ _ H n (ReadZero.t (src b l) 168 i) W).
   split;[exact A|]. change (0<=i /\ i+n<=168 /\ 168<2^32);lia. }
 assert (R:forall i,0<=i<168 -> ev d st (slice b l i 1)=value 1 (Z.b2z (Z.testbit z i))).
 { intros i I. destruct (G i 1 ltac:(lia) ltac:(lia) ltac:(lia)) as [X Y].
   rewrite Y,<-Reclaim.extract by lia. unfold StqWrite.cut in X |- *.
   destruct (ReadZero.bool1 _ X) as [q V]. rewrite V. destruct q;reflexivity. }
 pose proof (ReadZero.logical _ _ H _ _ _ _ _ B (R (valid b) ltac:(lia)) (R (busy b) ltac:(lia))) as Z0.
 pose proof (ArbKill.invert _ _ H _ _ _ _ _ D (tap_bit _ _ H _ _ _ (width_of _ _ _ C))) as V.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ E Z0 V) as U.
 rewrite (ReadRoute.bit_value _ _ _ _ U),(StqFastTypeQBWakePort.read _ _ _ _ _ H C (G (tagoff b) 7 ltac:(lia) ltac:(lia) ltac:(lia))) in N.
 rewrite !andb_true_iff,negb_true_iff in N. tauto.
Qed.

End PipelineHeldAsk.
