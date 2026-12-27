From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextBase.
Import StateNextBase.
Module StateNextTable.

(* x1..x31 in architectural register order. Each leaf compares the
   value after eight retirement slots with the current RAT/PRF lookup. *)
Record leaf := Leaf {
  cmp : Z; idx : nat; replay : Z; lhs_index : nat; arch : Z; rhs_index : nat
}.
Definition wired r :=
  row_at cells 158 (idx r) = Some (eqn (cmp r) (test (node (replay r)) (node (arch r)))) /\
  located 156 (lhs_index r) (replay r) 32 /\ located 110 (rhs_index r) (arch r) 32.
Definition leaves := [
  Leaf 173925 193 358274 481 173906 479;
  Leaf 173951 192 357844 480 173933 480;
  Leaf 173979 191 357424 479 173959 481;
  Leaf 174006 190 357002 478 173986 482;
  Leaf 174033 189 356575 477 174014 483;
  Leaf 174060 188 356123 476 174041 484;
  Leaf 174087 187 355672 475 174067 485;
  Leaf 174113 186 355221 474 174096 486;
  Leaf 174139 185 354771 473 174121 487;
  Leaf 174165 184 354333 472 174147 488;
  Leaf 174191 183 353914 471 174173 489;
  Leaf 174217 182 353470 470 174199 490;
  Leaf 174243 181 353063 469 174225 491;
  Leaf 174270 180 352638 468 174251 492;
  Leaf 174297 179 352211 467 174277 493;
  Leaf 174323 178 351761 466 174304 494;
  Leaf 174350 177 351313 465 174330 495;
  Leaf 174376 176 350856 464 174357 496;
  Leaf 174402 175 350403 463 174383 497;
  Leaf 174428 174 349959 462 174409 498;
  Leaf 174454 173 349517 461 174435 499;
  Leaf 174480 172 349075 460 174461 500;
  Leaf 174506 171 348674 459 174487 501;
  Leaf 174532 170 348267 458 174513 502;
  Leaf 174559 169 347849 457 174539 503;
  Leaf 174587 168 347398 456 174567 504;
  Leaf 174612 167 346946 455 174595 505;
  Leaf 174639 166 346503 454 174619 506;
  Leaf 174667 165 346043 453 174647 507;
  Leaf 174695 164 345590 452 174675 508;
  Leaf 174723 163 345148 451 174703 509].
Lemma certified : Forall wired leaves.
Proof. do 31 (apply Forall_cons; [vm_compute; repeat split|]);constructor. Qed.
Definition agrees st r := word st (replay r) = word st (arch r).
Definition discrepancy st := exists r, In r leaves /\ word st (replay r) <> word st (arch r).
Definition leaf_at i := nth i leaves (Leaf 0 0 0 0 0 0).
Lemma leaf_in i : (i<31)%nat -> In (leaf_at i) leaves.
Proof. intros B. apply nth_In. exact B. Qed.
End StateNextTable.
