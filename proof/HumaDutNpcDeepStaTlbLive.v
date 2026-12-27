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

From Huma Require Import HumaDutNpcDeepStaTlbLane.

From Huma Require Import HumaDutNpcDeepStaTlbPort HumaDutNpcDeepStaTlbWalk.
Import NpcDeepStaTlbLane NpcDeepStaTlbPort.

From Huma Require Import HumaDutPtwNextDFlow HumaDutPtwNextDChain HumaDutPtwNextValid
 HumaDutPtwNextHit HumaDutPtwNext HumaDutPtwNextTags.
Module NpcDeepStaTlbLive.
Import PtwDFlow PtwDSolve.
Lemma empty_all d st:observed d st -> routed d st -> flag st 271556=false ->
 sense st (286013,0)=false /\ sense st (285424,0)=false /\ sense st (284900,0)=false.
Proof.
 intros H U V. pose proof (start90061 _ _ H V) as X0. pose proof (start90067 _ _ H V) as Y0.
 pose proof PtwDChain.verified as J.
 pose proof (Forall_inv J) as G0. apply Forall_inv_tail in J.
 destruct (stage_ok _ _ _ H U G0 X0 Y0) as [[X1 Y1] _].
 pose proof (Forall_inv J) as G1. apply Forall_inv_tail in J.
 destruct (stage_ok _ _ _ H U G1 X1 Y1) as [[X2 Y2] _].
 pose proof (Forall_inv J) as G2. apply Forall_inv_tail in J.
 destruct (stage_ok _ _ _ H U G2 X2 Y2) as [[X3 Y3] _].
 pose proof (Forall_inv J) as G3. apply Forall_inv_tail in J.
 destruct (stage_ok _ _ _ H U G3 X3 Y3) as [[X4 Y4] _].
 pose proof (Forall_inv J) as G4. apply Forall_inv_tail in J.
 destruct (stage_ok _ _ _ H U G4 X4 Y4) as [[X5 Y5] _].
 pose proof (Forall_inv J) as G5. apply Forall_inv_tail in J.
 destruct (stage_ok _ _ _ H U G5 X5 Y5) as [[X6 Y6] _].
 exact (conj Y4 (conj Y5 Y6)).
Qed.
Definition entry i:=if Nat.eqb i 0 then 286013 else if Nat.eqb i 1 then 285424 else 284900.
Definition bad i:=nth i [L 92700 129 685;L 93240 129 686;L 93975 129 687] (L 0 0 0).
Definition fail i:=nth i [L 92699 124 164;L 93239 124 165;L 93974 124 166] (L 0 0 0).
Definition matched i:=nth i [L 92686 512 374;L 93227 512 665;L 93953 513 1] (L 0 0 0).
Definition req i:=t (ln (request (tr (path_at i)))) 32 12.
Lemma gates i:(i<3)%nat ->
 drives (bad i) 1 (VExprBinOp VBinLOr (node 271550) (op (fail i))) /\ atwidth (fail i) 1 /\
 drives (matched i) 1 (VExprBinOp VBinEq (node 271558) (tap_expr 20 (req i))) /\
 proper 20 (req i) /\
 (forall st,agree st (NpcDeepStaTlbWalk.guards i) ->
 sense st (id (bad i),0)=false /\ sense st (id (matched i),0)=true /\ sense st (entry i,0)=true).
Proof.
 destruct i as [|[|[|i]]];intro I;try lia;repeat (split;[solve [vm_compute;repeat constructor;discriminate]|]);
 intros st (A&B&C&_);exact (conj A (conj B C)).
Qed.
Lemma valid d st i:observed d st -> routed d st -> (i<3)%nat -> agree st (NpcDeepStaTlbWalk.guards i) ->
 PtwValid.ready st PtwValid.data_c=true /\ flag st 271550=false /\
 PtwTags.stored_v st false=bitSlice (word st (Stq.id (request (tr (path_at i))))) 12 32.
Proof.
 intros H U I X. destruct (gates _ I) as (A&B&C&D&G).
 destruct (G st X) as (Z0&M&R).
 split.
 - change (flag st 271556=true). destruct (flag st 271556) eqn:T;[reflexivity|].
   destruct (empty_all _ _ H U T) as (P&Q&Y). destruct i as [|[|[|i]]];try lia;
    [change (sense st (286013,0)=true) in R|change (sense st (285424,0)=true) in R|change (sense st (284900,0)=true) in R];congruence.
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
End NpcDeepStaTlbLive.
