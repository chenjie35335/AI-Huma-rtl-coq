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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
Module NpcRob.
Section FromRob.
Variables d st : State.
Hypothesis H : observed d st.
(* The compact ROB flush can only arise under single_commit. Both
   exception and interrupt carry it even if the BRU has not completed. *)
Lemma and_first k p n a b pa na pb nb :
  row_at cells p n = Some (assignment k 1 (VExprBinOp VBinLAnd (node a) (node b))) ->
  located pa na a 1 -> located pb nb b 1 ->
  word st k <> 0 -> word st a = 1.
Proof.
  intros E A B Nonzero.
  destruct (get _ _ H _ _ _ _ A) as [X U], (get _ _ H _ _ _ _ B) as [Y V].
  change (0 <= word st a < 2) in X.
  destruct (Z.eq_dec (word st a) 1) as [G|G]; [exact G|].
  assert (Z0 : word st a = 0) by lia.
  assert (Out : rd d st k = value 1 0).
  { apply (compute _ _ H _ _ _ _ _ _ E).
    unfold ev,RV.resize,RV.cast,node. cbn [evalExpr].
    unfold rd in U,V. rewrite U,V,Z0. reflexivity. }
  rewrite (read_eq _ _ _ (proj1 (lookup _ _ H _ _ _ E))) in Out.
  change (sfind k st = value 1 0) in Out. unfold word in Nonzero. rewrite Out in Nonzero. exact (False_rect _ (Nonzero eq_refl)).
Qed.
Lemma exception_flush : word st 89897 <> 0 -> word st 89879 = 1.
Proof.
  exact (and_first 89897 288 72 89879 89896 287 110 266 46
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto)).
Qed.
Lemma flush_single : word st 89879 <> 0 -> word st 58454 = 1.
Proof.
  exact (and_first 89879 287 110 58454 89878 286 41 269 585
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto)).
Qed.
Lemma flush_mask : word st 89879 <> 0 -> word st 58583 = 1.
Proof.
  intro F.
  pose proof (proj2 (get _ _ H 58454 1 286 41 ltac:(vm_compute;auto))) as S.
  rewrite (flush_single F) in S.
  pose proof (proj2 (get _ _ H 58582 8 295 230 ltac:(vm_compute;auto))) as G.
  assert (M : rd d st 58583 = value 8 1).
  { apply (compute _ _ H 58583 8 296 549
      (VExprCond (node 58454) (RV.lit 8 1) (node 58582)) _ ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in S,G. rewrite S,G. reflexivity. }
  rewrite (proj2 (get _ _ H 58583 8 296 549 ltac:(vm_compute;auto))) in M.
  now injection M.
Qed.
Lemma redirect : word st 89879 <> 0 -> word st 158389 = word st 331438.
Proof.
  intro F.
  pose proof (proj2 (mux _ _ H 158389 380 153 89879 331438 236995 _ _ _
    ltac:(vm_compute;reflexivity)
    (get _ _ H 89879 1 287 110 ltac:(vm_compute;auto))
    (get _ _ H 331438 32 378 32 ltac:(vm_compute;auto))
    (get _ _ H 236995 32 849 1023 ltac:(vm_compute;auto)))) as M.
  rewrite (proj2 (get _ _ H 158389 32 380 153 ltac:(vm_compute;auto))) in M.
  unfold branch in M. apply Z.eqb_neq in F. rewrite F in M. now injection M.
Qed.
End FromRob.
End NpcRob.
