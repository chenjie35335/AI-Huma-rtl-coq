From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
Import StqUpdate StqWrite StqTrace.
From Huma Require Import HumaDutStqDataSource HumaDutStqDataStage  HumaDutRetire.
Import StqDataSource StqDataStage.
Module PipelineExec.
(* Both store pipes select a packet, replace the recovery field, then apply reset.
   The payload layout is supplied by the corresponding RTL port certificate. *)
Lemma select_packet d st en picked next issue hold packet w b :
 observed d st -> at_pin en 1 ->
 ok issue -> ok hold -> ok packet ->
 len issue=w -> len hold=w -> len packet=w -> 0<w ->
 drives picked w (VExprCond (ref en) (rhs issue) (rhs hold)) ->
 drives next w (VExprCond (node 2) (rhs packet) (RV.lit w 0)) ->
 rd d st 2=value 1 (Z.b2z b) ->
 word st (id picked)=(if flag_of st en then contents st issue else contents st hold) /\
 word st (id next)=(if b then contents st packet else 0).
Proof.
 intros H A B C F WI WH WP W R S I.
 pose proof (eval_group _ _ _ H B) as X. rewrite WI in X.
 pose proof (eval_group _ _ _ H C) as Y. rewrite WH in Y.
 pose proof (eval_group _ _ _ H F) as Z. rewrite WP in Z.
 pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ R W (StqWrite.flagbit _ _ H _ A) X Y) as M.
 assert (O:good d st w (RV.lit w 0) 0) by (split;[split;[lia|apply Z.pow_pos_nonneg;lia]|reflexivity]).
 pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ S W I Z O) as N.
 split;[exact (result _ _ H _ _ _ _ R (proj2 M))|exact (result _ _ H _ _ _ _ S (proj2 N))].
Qed.
Lemma latch d st after src dst w off n :
 observed d st -> DutEdge.updates d st after ->
 0<n -> 0<=off -> off+n<=w -> w<2^32 -> at_pin src w ->
 row_at cells (pg dst) (ix dst)=Some (RV.Eqn (id dst) n true None
    (RV.resize n (slice src w off n))) ->
 word after (id dst)=cut (word st (id src)) off n.
Proof.
 intros H U W A B C N R.
 destruct (fragment _ _ H src w off n W A B C N) as [X E].
 pose proof (U _ _ _ R eq_refl eq_refl _ (resize_same _ _ _ _ _ W X E)) as T.
 cbn [RV.lhs] in T. unfold word. now rewrite T.
Qed.
Theorem step start env s j (prior:State->Z) (sampled:State->Z) (next:State->bool->Z) :
 DutTrace.legal start env s (S j) ->
 (forall d st after, observed d st -> DutEdge.updates d st after -> prior after=sampled st) ->
 (forall d st b, observed d st -> rd d st 2=value 1 (Z.b2z b) -> sampled st=next st b) ->
 prior (fst (s (S j)))=next (fst (s j)) (LoadLogic.flag (env j) 2).
Proof.
 intros L FF M. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 rewrite (FF _ _ _ H U).
 destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d' [H' [A D]]].
 destruct (D _ _ _ Retire.reset_row) as [x [B T]].
 change (0 <= x < 2) in B. change (sfind 2 (env j) = value 1 x) in T.
 apply (M _ _ _ H'). eapply eq_trans;[exact (A _ _ _ Retire.reset_row)|].
 change (sfind 2 (env j) = value 1 (Z.b2z (LoadLogic.flag (env j) 2))).
 unfold LoadLogic.flag,word. rewrite T. assert (x=0 \/ x=1) as [-> | ->] by lia;reflexivity.
Qed.
End PipelineExec.
