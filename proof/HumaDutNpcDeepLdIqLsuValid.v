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
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutArbBus HumaDutExLoadMux HumaDutExLoadResponse.
From Huma Require Import HumaDutNpcDeepLdIqLsuHasData HumaDutExLoadAgSelect HumaDutStq.
Module NpcDeepLdIqLsuValid.
Import NpcDeepLdIqLsuHasData ArbBus ExLoadMux.
Record net := N { use : link; request:link; grant:link; act:link; packet:link; enabled:link; bits:bus }.
Definition package a b c := Cat (Wire 2 (direct a 2)) (Cat (Wire 1 (direct b 1)) (Wire 9 (direct c 9))).
Definition line (i:nat) := match i with
 | 14%nat => N (L 94261 525 63) (L 94259 524 148) (L 94260 124 247) (L 245573 855 722)
    (L 283908 522 1068) (L 114336 553 85) (package (L 283786 521 108) (L 283902 521 110) (L 283788 521 109))
 | 15%nat => N (L 94286 525 133) (L 94284 524 217) (L 94285 124 248) (L 245584 855 733)
    (L 283643 522 1070) (L 114349 556 98) (package (L 283519 521 112) (L 283637 521 114) (L 283521 521 113))
 | 16%nat => N (L 94312 525 139) (L 94310 524 222) (L 94311 124 249) (L 245595 855 744)
    (L 283359 522 1072) (L 114364 558 206) (package (L 283225 521 116) (L 283351 521 118) (L 283227 521 117))
 | _ => N (L 94337 525 145) (L 94335 524 227) (L 94336 124 250) (L 245606 855 755)
    (L 283059 522 1074) (L 114379 561 206) (package (L 282925 521 120) (L 283052 521 122) (L 282927 521 121))
 end.
Definition layout r:=atwidth (grant r) 1 /\ atwidth (act r) 1 /\ ArbBus.valid (bits r) /\ width (bits r)=12 /\
 drives (use r) 1 (la (op (request r)) (op (grant r))) /\
 drives (request r) 1 (VExprBinOp VBinEq (tap_expr 3 (t (packet r) 12 9)) (RV.lit 3 1)) /\
 drives (packet r) 12 (VExprCond (op (act r)) (expr (bits r)) (RV.lit 12 0)) /\
 proper 3 (t (packet r) 12 9).
Lemma checked i : (14<=i<18)%nat -> layout (line i) /\ id (use (line i))=selected i.
Proof.
 intro I. assert (A:i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) by lia.
 destruct A as [->|[->|[->| ->]]];vm_compute;repeat constructor;discriminate.
Qed.
Lemma all d st r : observed d st -> layout r -> flag st (id (use r))=true -> flag st (id (act r))=true.
Proof.
 intros H (G&A&B&W&U&Y&D&V) E.
 pose proof (logical _ _ H _ _ _ _ _ U (tap_bit _ _ H _ _ _ (width_of _ _ _ Y)) (tap_bit _ _ H _ _ _ G)) as Z.
 rewrite (ReadRoute.bit_value _ _ _ _ Z) in E. apply andb_prop in E as [X _].
 pose proof (ArbBus.evaluate _ _ _ H B) as F. rewrite W in F.
 pose proof (ExLoadAgSelect.equal _ _ H (Stq.Pin (id (request r)) (ReadZero.page (request r)) (idx (request r))) 3 _ _ _ 1
   Y (good_tap _ _ H 3 (t (packet r) 12 9) ltac:(lia) V) ltac:(split;[lia|reflexivity])) as M.
 cbn [Stq.id] in M. rewrite (ReadRoute.bit_value _ _ _ _ M) in X.
 cbn [pick t key offset] in X.
 rewrite (ExLoadResponse.conditional _ _ H _ 12 _ _ _ _ _ 0 ltac:(lia) D
   (tap_bit _ _ H _ _ _ A) F ltac:(split;[lia|reflexivity])) in X.
 destruct (flag st (id (act r)));[reflexivity|discriminate].
Qed.
End NpcDeepLdIqLsuValid.
