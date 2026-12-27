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

Import Bus ReadZero.

From Huma Require Import HumaDutNpcDeepStaTlbMode HumaDutReclaim.
Import NpcDeepStaTlbMode.

Import HumaNative.

From Huma Require Import HumaDutPtwNextDrobCheck HumaDutPtwNextDPaths HumaDutPtwNextDChoice
 HumaDutPtwNextDSolve.
Import PtwDrobCheck PtwDPaths PtwDChoice.

From Huma Require Import HumaDutNpcDeepStaTlbChain.
Import NpcDeepStaTlbChain.

From Huma Require Import HumaDutNpcDeepLoadTlbLane.

From Huma Require Import HumaDutNpcDeepLoadTlbReply HumaDutNpcDeepLoadTlbPort HumaDutNpcDeepLoadTlbWalk.
Import NpcDeepLoadTlbLane NpcDeepLoadTlbPort.

Module NpcDeepLoadTlbDecision.
Definition assumptions i:facts:=[((id (off (wires i)),0),false);((id (noncanon (wires i)),0),false);((id (hit (wires i)),0),false)].
Definition evidence f g i path (x:ctrl):=
 PtwDChoice.check f g path ((place (fst x) 0,negb (snd x))::assumptions i) (Some (id (code (wires i)),0)).
Definition verified f g i path:=forallb (evidence f g i path) (NpcDeepLoadTlbWalk.guards i).
Lemma establish d st i path xs:observed d st -> routed d st ->
 holds st (assumptions i) -> sense st (id (code (wires i)),0)=true ->
 forallb (evidence cell ext i path) xs=true -> agree st xs.
Proof.
 intros H U A C. induction xs as [|[k b] xs IH];[intros;constructor|].
 cbn [forallb agree]. rewrite andb_true_iff. intros [E F]. split;[|exact (IH F)].
 destruct (Bool.bool_dec (sense st (place k 0)) b) as [P|P];[exact P|].
 assert (T:holds st ((place k 0,negb b)::assumptions i)).
 { replace (negb b) with (sense st (place k 0)) by (destruct b,(sense st (place k 0));cbn [negb];congruence).
   exact (more _ _ _ A). }
 pose proof (sound _ _ H U path _ (Some (id (code (wires i)),0)) T E) as Z0.
 change (sense st (id (code (wires i)),0)=false) in Z0. congruence.
Qed.
Theorem accept d st i path ps qs:observed d st -> routed d st -> (i<4)%nat ->
 NpcDeepLoadTlbLane.valid st (path_at i) -> NpcDeepStaTlbMode.direct st=false -> cached st i=false ->
 verified (cache cells ps) (cache inputs qs) i path=true ->
 agree st (NpcDeepLoadTlbWalk.guards i).
Proof.
 intros H U I V M K D. destruct (NpcDeepLoadTlbReply.accepted _ _ _ H U I V M) as (X&Y&Z0&_).
 destruct (NpcDeepLoadTlbLane.checked _ I) as (_&_&_&B&C&_&_&_&_&_&_&P&_).
 destruct (controls _ I) as (J&_).
 apply (establish d st i path _ H U).
 - intros p b [T|[T|[T|[]]]];inversion T;subst.
   + exact (eq_trans (sense_of _ _ _ H B) X).
   + exact (eq_trans (sense_of _ _ _ H C) Y).
   + exact (eq_trans (sense_of _ _ _ H J) K).
 - change (bitSlice (word st (id (code (wires i)))) 0 (0+1)=1) in Z0.
   change (Z.testbit (word st (id (code (wires i)))) 0=true). rewrite <- Reclaim.extract by lia. now apply Z.eqb_eq.
 - unfold verified in D. rewrite forallb_forall in D |- *. intros x A.
   unfold evidence. rewrite <- (PtwDSolve.restore ps qs). exact (D _ A).
Qed.
End NpcDeepLoadTlbDecision.
