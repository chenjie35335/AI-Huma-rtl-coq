From Huma Require Import HumaDutLoadCore.
From Huma Require Import HumaDutPipelineLoadPaMode HumaDutStq HumaDutStqStaBare HumaDutStqStaRequest.
Import StqStaBare StqStaRequest.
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

From Huma Require Import HumaDutNpcDeepStaTlbLane.

From Huma Require Import HumaDutNpcDeepStaTlbReply HumaDutNpcDeepStaTlbPort HumaDutNpcDeepStaTlbWalk.
Import NpcDeepStaTlbLane NpcDeepStaTlbPort.

From Huma Require Import HumaDutNpcDeepStaTlbAlive HumaDutNpcDeepStaTlbPass HumaDutNpcDeepStaTlbConsumed HumaDutExMulCapture.
Module PipelineDrobStaFlow.
Import NpcDeepStaTlbPass NpcDeepStaTlbWalk.
Definition assumptions i:facts:=[((id (off (wires i)),0),false);((id (noncanon (wires i)),0),false);((id (hit (wires i)),0),false)].
Definition evidence f g i h path (x:ctrl):=
 PtwDChoice.check f g path ((place (fst x) 0,negb (snd x))::assumptions i) (Some (id (code (wires i)),h)).
Definition verified f g i h path:=forallb (evidence f g i h path) (tl (NpcDeepStaTlbWalk.guards i)).
Lemma establish d st i h path xs:observed d st -> routed d st ->
 holds st (assumptions i) -> sense st (id (code (wires i)),h)=true ->
 forallb (evidence cell ext i h path) xs=true -> agree st xs.
Proof.
 intros H U A C. induction xs as [|[k b] xs IH];[intros;constructor|].
 cbn [forallb agree]. rewrite andb_true_iff. intros [E F]. split;[|exact (IH F)].
 destruct (Bool.bool_dec (sense st (place k 0)) b) as [P|P];[exact P|].
 assert (T:holds st ((place k 0,negb b)::assumptions i)).
 { replace (negb b) with (sense st (place k 0)) by (destruct b,(sense st (place k 0));cbn [negb];congruence).
   exact (more _ _ _ A). }
 pose proof (PtwDChoice.sound _ _ H U path _ (Some (id (code (wires i)),h)) T E) as Z0.
 change (sense st (id (code (wires i)),h)=false) in Z0. congruence.
Qed.
Definition params i:=let w:=wires i in [((id (hit w),0),false);((id (off w),0),false);
 ((id (noncanon w),0),false);((Stq.id (active (tr (path_at i))),0),true)]++
 map (fun x=>(place (fst x) 0,snd x)) (tl (NpcDeepStaTlbWalk.guards i)).
Definition test f g i:=verified f g i 0 (NpcDeepStaTlbAlive.tree i) && verified f g i 1 (NpcDeepStaTlbAlive.tree i).
Lemma checks:forallb (test (cache cells NpcDeepStaTlbAlive.pages) (cache inputs NpcDeepStaTlbAlive.ins)) (seq 0 3)=true.
Proof. vm_compute;reflexivity. Qed.
Definition route f g i:=certificate f g (params i) 1 (NpcDeepStaTlbConsumed.flow i) (RV.lit 1 1).
Lemma checked:forallb (route (cache cells NpcDeepStaTlbConsumed.pages) (cache inputs NpcDeepStaTlbConsumed.ins)) (seq 0 3)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem seen d st i:observed d st -> routed d st -> (i<3)%nat ->
 holds st (firstn 4 (params i)) ->
 (sense st (id(code(wires i)),0)=true \/ sense st (id(code(wires i)),1)=true) ->
 LoadLogic.flag st (id(NpcDeepStaTlbConsumed.consumed i))=true.
Proof.
 intros H U I F Z0.
 assert (As:holds st (assumptions i)).
 { intros p b [X|[X|[X|[]]]];apply F;cbn [params app firstn];cbn [In];tauto. }
 pose proof (proj1 (forallb_forall _ _) checks i ltac:(apply in_seq;lia)) as [J K]%andb_prop.
 assert (A:agree st (tl (NpcDeepStaTlbWalk.guards i))).
 { destruct Z0 as [C|C];[refine (establish _ _ _ _ (NpcDeepStaTlbAlive.tree i) _ H U As C _)|refine (establish _ _ _ _ (NpcDeepStaTlbAlive.tree i) _ H U As C _)].
   - unfold verified in J. rewrite forallb_forall in J |- *. intros x B. unfold evidence. rewrite <- (PtwDSolve.restore NpcDeepStaTlbAlive.pages NpcDeepStaTlbAlive.ins). exact (J _ B).
   - unfold verified in K. rewrite forallb_forall in K |- *. intros x B. unfold evidence. rewrite <- (PtwDSolve.restore NpcDeepStaTlbAlive.pages NpcDeepStaTlbAlive.ins). exact (K _ B). }
 assert (Y:holds st (params i)).
 { intros p b R. unfold params in R. apply in_app_or in R as [R|R].
   - apply F. exact R.
   - revert R A. generalize (tl (NpcDeepStaTlbWalk.guards i)). intro xs. induction xs as [|[x c] xs IH].
     + intros [].
     + intros [E|E] [D G];[cbn in E;inversion E;subst;auto|exact (IH E G)]. }
 pose proof (proj1 (forallb_forall _ _) checked i ltac:(apply in_seq;lia)) as J0.
 unfold route in J0. rewrite NpcDeepStaTlbPass.sound in J0.
 pose proof (carry d st (params i) 1 (NpcDeepStaTlbConsumed.flow i) (RV.lit 1 1) 1 H U Y ltac:(lia) ltac:(split;[lia|reflexivity]) J0) as E.
 unfold LoadLogic.flag. rewrite <- (NpcDeepStaTlbConsumed.target _ _ I),E. reflexivity.
Qed.
End PipelineDrobStaFlow.
