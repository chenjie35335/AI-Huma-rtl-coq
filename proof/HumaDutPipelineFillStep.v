From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutCapture HumaDutExLoadBits HumaDutExLoadResponse
 HumaDutMatchDecodeBus HumaDutStqFastTypeQBHeldFeedback.

Import StqFastTypeQBHeldFeedback.
From Huma Require Import HumaDutPipelineRetryPins.

Import PipelineRetryPins.
From Huma Require Import HumaDutPipelineRetryRoute HumaDutRobFlags HumaDutReclaim.

From Huma Require Import HumaDutPipelineRetryCause.

From Huma Require Import HumaDutPipelineFillPins.
Import PipelineFillPins.

From Huma Require Import HumaDutPipelineFillMux.
Import PipelineFillMux.

Import ArbBus ExLoadBits.
From Huma Require Import HumaDutPipelineFillMshr.
Import PipelineFillMshr.
From Huma Require Import HumaDutPipelineFillBits.
Import PipelineFillBits.
From Huma Require Import HumaDutPipelineFillAccept.
Import PipelineFillAccept.
From Huma Require Import HumaDutPipelineFillControl.
Import PipelineFillControl.
Module PipelineFillStep.
Definition stored st:=flag st 271377=true -> marked st table (word st 271376)=true.
Definition retained st:=flag st 185496=true /\ flag st 185775=false.
Section Reading.
Variables d st:State.
Hypothesis H:observed d st.
Lemma early:flag st 185245=false -> flag st 185775=false.
Proof.
 intro E. destruct (flag st 185775) eqn:F;[|reflexivity].
 destruct design as (A&B&C&D&X&Y&Z0&_).
 pose proof (proj1 (high _ _ H _ _ (p 185774 111 484) D (width_of _ _ _ C) Z0 F)) as F1.
 pose proof (proj1 (high _ _ H _ _ (p 185772 16 139) C (width_of _ _ _ B) Y F1)) as F2.
 pose proof (proj1 (high _ _ H _ _ (p 185770 130 309) B (width_of _ _ _ A) X F2)) as F3.
 destruct status as (_&_&_&_&_&_&OK).
 pose proof (proj1 (high _ _ H _ _ _ A (width_of _ _ _ OK) (proj1 (proj2 (proj2 incoming))) F3)) as X1.
 change (flag st 185245=true) in X1. congruence.
Qed.
Lemma route:
 (flag st 185496=flag st 271377 || flag st 185488) /\
 head st=(if flag st 185488 then pick st 3 (t inputid 4 0) else word st 271376) /\
 (flag st 271377=true -> flag st 185488=false).
Proof.
 destruct routes as (_&_&_&V&D&R&N&A&_&T&Q&P&F).
 split;[exact (ReadRoute.bit_value _ _ _ _ (PipelineRetryRoute.combine _ _ H _ _ _ _ _ F
   (tap_bit _ _ H _ _ _ V) (tap_bit _ _ H _ _ _ (width_of _ _ _ T))))|].
 split;[exact (ExLoadResponse.conditional _ _ H _ 3 _ _ _ _ _ _ ltac:(lia) Q
   (tap_bit _ _ H _ _ _ (width_of _ _ _ T)) (Bus.good_tap _ _ H 3 _ ltac:(lia) P) (PhysicalPc.get _ _ H _ _ _ _ D))|].
 intro Y. destruct (flag st 185488) eqn:X;[|reflexivity].
 destruct routes as (_&_&_&_&_&_&_&_&K&_).
 pose proof (proj1 (high _ _ H _ _ _ T (width_of _ _ _ A) (width_of _ _ _ K) X)) as G.
 pose proof (proj1 (high _ _ H _ _ (p 268485 871 1222) A (width_of _ _ _ N) R G)) as U.
 rewrite (ReadRoute.bit_value _ _ _ _ (PipelineRetryCause.invert _ _ H _ _ _ N (tap_bit _ _ H _ _ _ V))) in U.
 change (negb (flag st 271377)=true) in U. rewrite Y in U. discriminate U.
Qed.
Lemma owns:stored st -> retained st -> 0<=head st<8 /\ marked st after_done (head st)=true.
Proof.
 intros K [V F]. destruct route as (A&B&C).
 assert (D:0<=head st<8 /\ marked st after_nf (head st)=true).
 { destruct (flag st 185488) eqn:G.
   - destruct (acquired _ _ H G) as [i [I U]].
     destruct (selected _ _ H _ I U) as (E&T&N).
     change (head st=bitSlice (word st 268484) 0 3) in B. rewrite E in B.
     assert (R:head st=i) by (rewrite B,bitSlice_alt by lia;unfold bitSlice';rewrite Z.div_1_r,Z.mod_small by lia;reflexivity).
     rewrite R. exact (conj I (after _ _ H _ I T (or_introl N))).
   - rewrite orb_false_r in A. rewrite A in V. rewrite B.
     pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 routes))))))) as R.
     exact (conj R (after _ _ H _ R (K V) (or_intror V))). }
 destruct D as [I M]. split;[exact I|].
 destruct gates as (_&_&R&_&_&_&_&_&_&_&_&_&X&Y&Z0).
 rewrite (land _ _ H _ _ _ _ I (width_of _ _ _ X) (width_of _ _ _ Y) Z0),M,andb_true_l.
 unfold marked. rewrite (ExLoadBits.drive _ _ H _ 8 _ _ ltac:(lia) Y (inverted d st _ _ _ (sized d st 8 _ _ ltac:(lia) (group_read _ _ H _ R))) _ I),
   (lane_of _ _ H _ _ I R).
 destruct (path _ I) as (_&J&W&_). destruct design as (_&_&_&U&_).
 rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ J
   (tap_bit _ _ H _ _ _ (width_of _ _ _ U)) (tap_bit _ _ H _ _ _ W))).
 change (flag st (id finished)=false) in F. rewrite F. reflexivity.
Qed.
End Reading.
Lemma transition init env s j:DutTrace.legal init env s (S j) ->
 let st:=fst(s j) in let aft:=fst(s(S j)) in
 (flag aft 271377=true <-> MatchDecodeBus.powered (env j)=true /\ retained st) /\
 word aft 271376=head st /\
 (forall i,0<=i<8 -> MatchDecodeBus.powered (env j)=true -> marked st after_done i=true -> marked aft table i=true).
Proof.
 intro L. cbv zeta.
 destruct design as (_&_&_&O&_&_&_&N&A&T&M&Z0&Y&V&W).
 destruct routes as (_&_&_&_&B&_&_&_&_&D&F&_&_).
 destruct gates as (_&_&_&S0&_).
 destruct (DutEdge.at_edge _ _ _ _ L) as [e [R U]].
 pose proof (Capture.capture _ _ _ R U _ _ _ Y) as Y1.
 pose proof (Capture.capture _ _ _ R U _ _ _ V) as V1.
 pose proof (Capture.capture _ _ _ R U _ _ _ W) as W1.
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H P]].
 change (word (fst(s(S j))) 271377=word (fst(s j)) (id heldff)) in Y1.
 change (word (fst(s(S j))) 271376=word (fst(s j)) (id idff)) in V1.
 change (word (fst(s(S j))) (id table)=word (fst(s j)) (id validff)) in W1.
 rewrite (MatchDecodeBus.mask _ _ _ _ _ _ _ _ _ H P T ltac:(lia) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ A))) in Y1.
 rewrite (MatchDecodeBus.mask _ _ _ _ _ _ _ _ _ H P Z0 ltac:(lia) (evaluate _ _ _ H S0)) in W1.
 rewrite (ExLoadResponse.conditional _ _ H _ 3 _ _ _ _ _ _ ltac:(lia) M
  (tap_bit _ _ H _ _ _ (width_of _ _ _ D)) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ F)) (PhysicalPc.get _ _ H _ _ _ _ B)) in V1.
 split.
 - unfold flag at 1. rewrite Y1.
   destruct (MatchDecodeBus.powered (env j)) eqn:J;[|split;[discriminate|intros [K _];discriminate K]].
   change (flag (fst(s j)) (id active)=true <-> true=true /\ retained (fst(s j))).
   rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ A
     (tap_bit _ _ H _ _ _ (proj1 (proj2 (proj2 incoming)))) (PipelineRetryCause.invert _ _ H _ _ _ N (tap_bit _ _ H _ _ _ (width_of _ _ _ O))))),
     andb_true_iff,negb_true_iff. unfold retained. split;[intro K;exact (conj eq_refl K)|exact (@proj2 _ _)].
 - split.
   + change (word (fst(s(S j))) 271376=if flag (fst(s j)) 185488 then head (fst(s j)) else word (fst(s j)) 271376) in V1.
     rewrite V1. destruct (route _ _ H) as (_&E&_). rewrite E.
     destruct (flag (fst(s j)) 185488);reflexivity.
   + intros i I J G. unfold marked. rewrite W1,J,(lane_of _ _ H _ _ I S0).
     destruct (path _ I) as (_&_&_&C&Q&K).
     assert (A0:PhysicalGuard.read d (fst(s j)) (id (survivor i))
       ((pick (fst(s j)) 1 (t after_done 8 i)=?1) || (pick (fst(s j)) 1 (t alloc 8 i)=?1))).
     { apply (Frame.compute _ _ H _ _ _ _ _ _ C).
       pose proof (RobFlags.bit_at _ _ H _ Q) as X. pose proof (RobFlags.bit_at _ _ H _ K) as X1.
       unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in X,X1. rewrite X,X1.
       destruct (pick (fst(s j)) 1 (t after_done 8 i)=?1),(pick (fst(s j)) 1 (t alloc 8 i)=?1);reflexivity. }
     rewrite (ReadRoute.bit_value _ _ _ _ A0).
     assert (M0:(pick (fst(s j)) 1 (t after_done 8 i)=?1)=true) by (unfold marked,test in G;rewrite <-Reclaim.extract in G by lia;exact G).
     rewrite M0. reflexivity.
Qed.
End PipelineFillStep.
