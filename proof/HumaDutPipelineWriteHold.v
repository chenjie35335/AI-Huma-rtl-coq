From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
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
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutArbBus HumaDutExLoadResponse.
From Huma Require Import HumaDutExMulCapture HumaDutCapture.

Import ExMulCapture.
From Huma Require Import HumaDutPipelineWriteCache.
Import PipelineWriteCache.
From Huma Require Import HumaDutPipelineWriteReq.
Import PipelineWriteReq.
From Huma Require Import HumaDutPipelineWriteBits.
Import PipelineWriteBits.
From Huma Require Import HumaDutPipelineWriteValid.
Import PipelineWriteValid.

From Huma Require Import HumaDutPipelineWriteInput.
Module PipelineWriteHold.
Record pins:=R { outer:link; second:link; third:link; fourth:link; last:link; save:link }.
Definition wires (i:nat):=match i with
 |14%nat=>R (L 327398 816 812) (L 327397 816 579) (L 327396 816 218) (L 327395 815 633) (L 327394 815 334) (L 327355 815 326)
 |15%nat=>R (L 327393 816 811) (L 327392 816 578) (L 327391 816 217) (L 327390 815 632) (L 327389 815 333) (L 327350 815 324)
 |16%nat=>R (L 327388 816 810) (L 327387 816 577) (L 327386 816 216) (L 327385 815 631) (L 327384 815 332) (L 327346 815 322)
 |_=>R (L 327383 816 809) (L 327382 816 576) (L 327381 816 215) (L 327380 815 630) (L 327379 815 331) (L 327341 815 320)
 end.
Definition blank i:=380625-3*(Z.of_nat i-14).
Definition test i n:=input_at (blank i-Z.of_nat n) 8 ((29-3*(i-14))-n)%nat.
Definition dummy i n:=node (blank i-Z.of_nat n).
Definition layout i:=let p:=wires i in let a:=parked (row i) in
 ArbBus.field pending (Z.of_nat i-14) 1=Some (Some (direct (outer p) 1)) /\
 test i 0 /\ test i 1 /\ test i 2 /\
 drives (outer p) 1 (VExprCond (node 2) (op (second p)) (dummy i 0)) /\
 drives (second p) 1 (VExprCond (op a) (RV.lit 1 0) (op (third p))) /\
 drives (third p) 1 (VExprCond (node 2) (op (fourth p)) (dummy i 1)) /\
 drives (fourth p) 1 (VExprCond (op a) (dummy i 2) (op (last p))) /\
 drives (last p) 1 (VExprCond (tap_expr 1 (line7 rise i)) (RV.lit 1 1) (tap_expr 1 (line7 oldV i))) /\
 atwidth a 1 /\ proper 1 (line7 rise i) /\ proper 1 (line7 oldV i) /\
 drives (save p) 32 (VExprCond (tap_expr 1 (line7 rise i)) (op (slot i)) (op (saved i))) /\
 Capture.ff 32 (direct (saved i) 32) (direct (save p) 32).
Lemma verify i:(14<=i<18)%nat -> layout i.
Proof.
 intro I. assert (A:i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) by lia.
 destruct A as [->|[->|[->| ->]]];vm_compute;repeat constructor;discriminate.
Qed.
Lemma step d st i:observed d st -> routed d st -> PhysicalGuard.read d st 2 true ->
 (14<=i<18)%nat -> flag st (id (outer (wires i)))=true ->
 start st i=true \/ waiting st i=true.
Proof.
 intros H R T I F. destruct (verify _ I) as (_&A&B&C&D&E&G&M&N&Z&J&K&_).
 unfold test in A,B,C. unfold dummy in D,G,M.
 rewrite (PipelineWriteInput.yes _ _ H R _ _ _ _ _ A D (width_of _ _ _ E) T) in F.
 unfold flag in F. rewrite (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 0 _ ltac:(lia) E
   (tap_bit _ _ H _ _ _ Z) ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ G))) in F.
 destruct (flag st (id (parked (row i)))) eqn:V;[discriminate F|].
 change (flag st (id (third (wires i)))=true) in F.
 rewrite (PipelineWriteInput.yes _ _ H R _ _ _ _ _ B G (width_of _ _ _ M) T),
   (PipelineWriteInput.no _ _ H R _ _ _ _ _ _ C M (width_of _ _ _ N) Z V) in F.
 destruct (start st i) eqn:S0;[now left|]. right.
 assert (Q:PhysicalGuard.read d st (id (last (wires i))) (waiting st i)).
 { apply (compute _ _ H _ _ _ _ _ _ N). pose proof (tap7 _ _ _ _ H I J) as X.
   pose proof (tap7 _ _ _ _ H I K) as Y. unfold start in S0. rewrite S0 in X.
   unfold ev,RV.resize,RV.cast in *. cbn [evalExpr] in *. rewrite X,Y.
   unfold waiting. destruct (nthBit st (id oldV) i);reflexivity. }
 now rewrite <- (ReadRoute.bit_value _ _ _ _ Q).
Qed.
End PipelineWriteHold.
