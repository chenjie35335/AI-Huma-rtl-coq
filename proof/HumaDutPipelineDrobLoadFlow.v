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

From Huma Require Import HumaDutNpcDeepLoadTlbLane.

From Huma Require Import HumaDutNpcDeepLoadTlbReply HumaDutNpcDeepLoadTlbPort HumaDutNpcDeepLoadTlbWalk.
Import NpcDeepLoadTlbLane NpcDeepLoadTlbPort.

From Huma Require Import HumaDutNpcDeepLoadTlbAlive HumaDutNpcDeepLoadTlbPass HumaDutNpcDeepLoadTlbConsumed HumaDutExMulCapture.
Module PipelineDrobLoadFlow.
Import NpcDeepLoadTlbPass NpcDeepLoadTlbWalk.
Definition assumptions i:facts:=[((id (off (wires i)),0),false);((id (noncanon (wires i)),0),false);((id (hit (wires i)),0),false)].
Definition evidence f g i h path (x:ctrl):=
 PtwDChoice.check f g path ((place (fst x) 0,negb (snd x))::assumptions i) (Some (id (code (wires i)),h)).
Definition verified f g i h path:=forallb (evidence f g i h path) (tl (NpcDeepLoadTlbWalk.guards i)).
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
 ((id (noncanon w),0),false);((id (PipelineLoadPaMode.f (PipelineLoadPaMode.row (path_at i))),0),true)]++
 map (fun x=>(place (fst x) 0,snd x)) (tl (NpcDeepLoadTlbWalk.guards i)).
Definition test f g i:=verified f g i 0 (NpcDeepLoadTlbAlive.tree i) && verified f g i 1 (NpcDeepLoadTlbAlive.tree i).
Lemma checks:forallb (test (cache cells NpcDeepLoadTlbAlive.pages) (cache inputs NpcDeepLoadTlbAlive.ins)) (seq 0 4)=true.
Proof. vm_compute;reflexivity. Qed.
Definition route f g i:=certificate f g (params i) 1 (NpcDeepLoadTlbConsumed.flow i) (RV.lit 1 1).
Lemma checked:forallb (route (cache cells NpcDeepLoadTlbConsumed.pages) (cache inputs NpcDeepLoadTlbConsumed.ins)) (seq 0 4)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem seen d st i:observed d st -> routed d st -> (i<4)%nat ->
 holds st (firstn 4 (params i)) ->
 (sense st (id(code(wires i)),0)=true \/ sense st (id(code(wires i)),1)=true) ->
 LoadLogic.flag st (id(NpcDeepLoadTlbConsumed.consumed i))=true.
Proof.
 intros H U I F Z0.
 assert (As:holds st (assumptions i)).
 { intros p b [X|[X|[X|[]]]];apply F;cbn [params app firstn];cbn [In];tauto. }
 pose proof (proj1 (forallb_forall _ _) checks i ltac:(apply in_seq;lia)) as [J K]%andb_prop.
 assert (A:agree st (tl (NpcDeepLoadTlbWalk.guards i))).
 { destruct Z0 as [C|C];[refine (establish _ _ _ _ (NpcDeepLoadTlbAlive.tree i) _ H U As C _)|refine (establish _ _ _ _ (NpcDeepLoadTlbAlive.tree i) _ H U As C _)].
   - unfold verified in J. rewrite forallb_forall in J |- *. intros x B. unfold evidence. rewrite <- (PtwDSolve.restore NpcDeepLoadTlbAlive.pages NpcDeepLoadTlbAlive.ins). exact (J _ B).
   - unfold verified in K. rewrite forallb_forall in K |- *. intros x B. unfold evidence. rewrite <- (PtwDSolve.restore NpcDeepLoadTlbAlive.pages NpcDeepLoadTlbAlive.ins). exact (K _ B). }
 assert (Y:holds st (params i)).
 { intros p b R. unfold params in R. apply in_app_or in R as [R|R].
   - apply F. exact R.
   - revert R A. generalize (tl (NpcDeepLoadTlbWalk.guards i)). intro xs. induction xs as [|[x c] xs IH].
     + intros [].
     + intros [E|E] [D G];[cbn in E;inversion E;subst;auto|exact (IH E G)]. }
 pose proof (proj1 (forallb_forall _ _) checked i ltac:(apply in_seq;lia)) as J0.
 unfold route in J0. rewrite NpcDeepLoadTlbPass.sound in J0.
 pose proof (carry d st (params i) 1 (NpcDeepLoadTlbConsumed.flow i) (RV.lit 1 1) 1 H U Y ltac:(lia) ltac:(split;[lia|reflexivity]) J0) as E.
 unfold LoadLogic.flag. rewrite <- (NpcDeepLoadTlbConsumed.target _ _ I),E. reflexivity.
Qed.
End PipelineDrobLoadFlow.
