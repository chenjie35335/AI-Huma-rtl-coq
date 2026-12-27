From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutEdge.
Import Bus LoadLogic.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract.

From Huma Require Import HumaDutMatchPipeEdge.

From Huma Require Import HumaDutGprPositiveFlow.
Module CsrPathIqRs1.
Import MatchExtract MatchPipe MatchDecodeBus.
Definition raw i:=nth i [182959;182983;182990;183016;183041;183069;183097;183116] 0.
Definition ren i:=235527+35*Z.of_nat i.
Definition feeds i:=
 let b:=rename_stage i in
 seek (fresh b) 154 7=Some (raw i,0) /\ seek (stale b) 154 7=Some (ren i,0) /\
 MatchPipeEdge.r_ff 7 (ren i) i 154.
Lemma layout i:(i<8)%nat -> feeds i.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Definition db st i:=slice st (single (raw i)) 7.
Definition rb st i:=slice st (single (ren i)) 7.
Definition wb st i:=cut (word st (in_key i)) 154 7.
Lemma latchR start env s j i :
  DutTrace.legal start env s (S j) -> (i<8)%nat ->
  rb (fst (s (S j))) i = wb (fst (s j)) i.
Proof.
  intros L I. destruct (DutEdge.at_edge _ _ _ _ L) as [v [G U]].
  destruct (layout _ I) as (_&_&T).
  exact (MatchPipeEdge.capture _ _ _ _ _ _ _ _ _ _ _ _ G U T ltac:(lia)).
Qed.
Lemma dispatch start env s j i :
  DutTrace.legal start env s j -> (i<8)%nat ->
  let st:=fst (s j) in wb st i =
  if powered (env j) then if take_rename st then db st i else rb st i else 0.
Proof.
  intros L I st. destruct (reset _ _ _ _ L) as [d [H R]].
  destruct (certified i I) as (_&_&_&_&_&_&_&_&T&X).
  destruct (layout i I) as (A&B&_).
  unfold wb,st. rewrite (mask _ _ _ _ _ _ _ _ _ H R T ltac:(lia) (PhysicalPc.get d st H _ _ _ _ X)).
  destruct (powered _);[|reflexivity].
  exact (GprPositiveFlow.stage_value d st (rename_stage i) 212 180 118 223849 154 (raw i) (ren i) 7 H
    (proj1 (Forall_forall _ _) MatchRename.certified_all _ (@nth_In stage i MatchRename.stages MatchRename.s0 I))
    (tap_bit d st H 223849 453 15 ltac:(vm_compute;auto))
    ltac:(lia) ltac:(lia) ltac:(lia) A B).
Qed.
End CsrPathIqRs1.
