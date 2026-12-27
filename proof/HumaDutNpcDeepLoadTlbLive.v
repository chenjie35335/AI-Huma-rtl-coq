From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutReadRoute HumaDutStq HumaDutStqStaBare HumaDutStqStaRequest.
Import StqStaRequest StqStaBare.

From Huma Require Import HumaDutNpcDeepStaTlbMode.
Import NpcDeepStaTlbMode.

Import HumaNative.

From Huma Require Import HumaDutPtwNextDPaths HumaDutPtwNextDSolve.
Import PtwDPaths.

From Huma Require Import HumaDutNpcDeepStaTlbChain.
Import NpcDeepStaTlbChain.

From Huma Require Import HumaDutNpcDeepLoadTlbLane.

From Huma Require Import HumaDutNpcDeepLoadTlbPort HumaDutNpcDeepLoadTlbWalk.
Import NpcDeepLoadTlbLane NpcDeepLoadTlbPort.

From Huma Require Import HumaDutPtwNextDFlow HumaDutPtwNextDChain HumaDutPtwNextValid
 HumaDutPtwNextHit HumaDutPtwNext HumaDutPtwNextTags.
From Huma Require Import HumaDutNpcDeepLoadTlbHits HumaDutNpcDeepStaTlbThreshold.
Module NpcDeepLoadTlbLive.
Import PtwDFlow PtwDSolve.
Lemma empty_all d st:observed d st -> routed d st -> flag st 271556=false ->
 sense st (90067,0)=false /\ sense st (288483,0)=false /\ sense st (287192,0)=false /\ sense st (286634,0)=false.
Proof.
 intros H U V. pose proof (start90061 _ _ H V) as X0. pose proof (start90067 _ _ H V) as Y0.
 pose proof PtwDChain.verified as J.
 pose proof (Forall_inv J) as G0. apply Forall_inv_tail in J.
 destruct (stage_ok _ _ _ H U G0 X0 Y0) as [[X1 Y1] _].
 pose proof (Forall_inv J) as G1. apply Forall_inv_tail in J.
 destruct (stage_ok _ _ _ H U G1 X1 Y1) as [[X2 Y2] _].
 pose proof (Forall_inv J) as G2. apply Forall_inv_tail in J.
 destruct (stage_ok _ _ _ H U G2 X2 Y2) as [[X3 Y3] _].
 exact (conj Y0 (conj Y1 (conj Y2 Y3))).
Qed.
Definition entry i:=nth i [90067;288483;287192;286634] 0.
Definition bad i:=nth i [L 90536 124 177;L 91083 124 178;L 91629 124 179;L 92157 124 180] (L 0 0 0).
Definition fail i:=nth i [L 90535 121 378;L 91082 121 379;L 91628 121 380;L 92156 121 381] (L 0 0 0).
Definition matched i:=nth i [L 90524 541 335;L 91071 541 696;L 91616 542 279;L 92144 542 638] (L 0 0 0).
Definition req i:=t (NpcDeepStaTlbThreshold.va (NpcDeepLoadTlbHits.source i)) 86 57.
Lemma gates i:(i<4)%nat ->
 drives (bad i) 1 (VExprBinOp VBinLOr (node 271550) (op (fail i))) /\ atwidth (fail i) 1 /\
 drives (matched i) 1 (VExprBinOp VBinEq (node 271558) (tap_expr 20 (req i))) /\
 proper 20 (req i) /\
 (forall st,agree st (NpcDeepLoadTlbWalk.guards i) ->
 sense st (id (bad i),0)=false /\ sense st (id (matched i),0)=true /\ sense st (entry i,0)=true).
Proof.
 destruct i as [|[|[|[|i]]]];intro I;try lia;repeat (split;[solve [vm_compute;repeat constructor;discriminate]|]);
 intros st (A&B&C&_);exact (conj A (conj B C)).
Qed.
Lemma valid d st i:observed d st -> routed d st -> (i<4)%nat -> agree st (NpcDeepLoadTlbWalk.guards i) ->
 PtwValid.ready st PtwValid.data_c=true /\ flag st 271550=false /\
 PtwTags.stored_v st false=pick st 20 (req i).
Proof.
 intros H U I X. destruct (gates _ I) as (A&B&C&D&G).
 destruct (G st X) as (Z0&M&R).
 split.
 - change (flag st 271556=true). destruct (flag st 271556) eqn:T;[reflexivity|].
   destruct (empty_all _ _ H U T) as (P&Q&Y&Z). destruct i as [|[|[|[|i]]]];try lia;
    [change (sense st (90067,0)=true) in R|change (sense st (288483,0)=true) in R|change (sense st (287192,0)=true) in R|change (sense st (286634,0)=true) in R];congruence.
 - split.
   + pose proof (low _ _ Z0) as T.
     pose proof (PtwNext.lor _ _ H _ _ _ _ _ _ _ A
       (tap_bit _ _ H 271550 874 298 ltac:(vm_compute;auto)) (tap_bit _ _ H _ _ _ B)) as V.
     rewrite (ReadRoute.bit_value _ _ _ _ V),orb_false_iff in T. exact (proj1 T).
   + pose proof (PtwHit.equal _ _ H _ _ _ 20 (node 271558) (tap_expr 20 (req i)) _ _ C
      (PhysicalPc.get _ _ H 271558 20 874 306 ltac:(vm_compute;auto)) (Bus.good_tap _ _ H 20 _ ltac:(lia) D)) as E.
     change (sense st (place (fulltap (matched i)) 0)=true) in M.
     rewrite (sense_of _ _ _ H (width_of _ _ _ C)),(ReadRoute.bit_value _ _ _ _ E) in M.
     apply Z.eqb_eq in M. exact M.
Qed.
End NpcDeepLoadTlbLive.
