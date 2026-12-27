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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import Bus LoadLogic ReadZero.

From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchPipe HumaDutMatchExtract HumaDutMatchTree
 HumaDutMatchFtqLogic HumaDutStqWrite.
From Huma Require Import HumaDutMatchDecode.

From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchReplay.

From Huma Require Import HumaDutMatchRename.
From Huma Require Import HumaDutPc.
Module PipelineField.
Import MatchTree MatchExtract MatchPipe MatchDecodeBus.
Lemma stage_value d st a w x y ctl o k l n :
  observed d st -> correct w x y ctl a -> PhysicalGuard.read d st ctl (flag st ctl) ->
  0<=o -> 0<n -> o+n<=w ->
  seek (fresh a) o n=Some (k,0) -> seek (stale a) o n=Some (l,0) ->
  cut (word st (id (dest a))) o n =
    if flag st ctl then slice st (single k) n else slice st (single l) n.
Proof.
  intros H [[D [W [B _]]] [T U]] R O N X A C.
  pose proof (evaluate d st _ H T) as M. rewrite W in M.
  pose proof (evaluate d st _ H U) as Y. rewrite B in Y.
  rewrite (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ D ltac:(lia) R M Y)).
  destruct (flag st ctl).
  - exact (extract st (fresh a) o n k 0 T O N ltac:(lia) A).
  - exact (extract st (stale a) o n l 0 U O N ltac:(lia) C).
Qed.
Definition offset i o := high i-146+o.
Lemma decode start env s j i o n src dst :
 DutTrace.legal start env s (S j) -> (i<8)%nat ->
 0<=o -> 0<n -> o+n<=146 ->
 seek bus (offset i o) n=Some (output_key i,o) ->
 seek (fresh (decode_stage i)) o n=Some (src,0) ->
 seek (stale (decode_stage i)) o n=Some (dst,0) ->
 d_ff i n dst (offset i o) ->
 let st:=fst (s j) in slice (fst (s (S j))) (single dst) n =
 if powered (env j) then
   if take_decode st then slice st (single src) n else slice st (single dst) n else 0.
Proof.
 intros L I Lo W Hi A B C F st. destruct (DutEdge.at_edge _ _ _ _ L) as [v [G U]].
  rewrite (MatchPipeEdge.capture _ _ _ _ _ _ _ _ _ _ _ _ G U F ltac:(lia)).
  destruct (reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H R]].
  pose proof (evaluate d _ bus H checked_bus) as V. rewrite width_bus in V.
  rewrite (mask _ _ _ _ _ _ _ _ _ H R bus_eq ltac:(lia) V).
  destruct (powered _).
  - assert (M:0<=offset i o /\ offset i o+n<=width_of_tree bus) by
      (rewrite width_bus;unfold offset,high;lia).
    rewrite (extract (fst (s j)) bus (offset i o) (n) (output_key i) (o) checked_bus (proj1 M)
      ltac:(lia) (proj2 M) A).
    exact (stage_value d st (decode_stage i) 178 146 122 177216 (o) (src) (dst) (n) H
      (proj1 (Forall_forall _ _) MatchDecode.certified_all _ (@nth_In stage i MatchDecode.stages MatchDecode.s0 I))
      (tap_bit d st H 177216 538 121 ltac:(vm_compute;auto))
      ltac:(lia) ltac:(lia) ltac:(lia) B C).
  - unfold cut,StqWrite.cut,bitSlice. now rewrite Z.shiftr_0_l,Z.land_0_l.
Qed.

Lemma rename start env s j i o n src dst :
 DutTrace.legal start env s j -> (i<8)%nat ->
 0<=o -> 0<n -> o+n<=212 ->
 seek (fresh (rename_stage i)) o n=Some (src,0) ->
 seek (stale (rename_stage i)) o n=Some (dst,0) ->
 let st:=fst (s j) in cut (word st (in_key i)) o n =
 if powered (env j) then
   if take_rename st then slice st (single src) n else slice st (single dst) n else 0.
Proof.
 intros L I Lo W Hi A B st. destruct (reset _ _ _ _ L) as [d [H R]].
  destruct (certified i I) as (_&_&_&_&_&_&_&_&T&X).
  unfold st. rewrite (mask _ _ _ _ _ _ _ _ _ H R T ltac:(lia) (PhysicalPc.get d st H _ _ _ _ X)).
  destruct (powered _);[|unfold cut,StqWrite.cut,bitSlice;now rewrite Z.shiftr_0_l,Z.land_0_l].
  exact (stage_value d st (rename_stage i) 212 180 118 223849 (o) (src) (dst) (n) H
    (proj1 (Forall_forall _ _) MatchRename.certified_all _ (@nth_In stage i MatchRename.stages MatchRename.s0 I))
    (tap_bit d st H 223849 453 15 ltac:(vm_compute;auto))
    ltac:(lia) ltac:(lia) ltac:(lia) A B).
Qed.
End PipelineField.
