From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.

Import Bus ReadZero.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutExLoadMux.
Import ExLoadMux.

From Huma Require Import HumaDutExLoadPort HumaDutCapture HumaDutLdOwnerRead
 HumaDutNpcDeepLdIqLsuStage HumaDutNpcDeepLdIqLsuPairs.
Import Select NpcDeepLdIqLsuStage.
From Huma Require Import HumaDutPipelineEpochArray HumaDutPipelineEpochAccess.
From Huma Require Import HumaDutPipelineEpoch HumaDutExLoadArray HumaDutExLoadMeta
 HumaDutNpcDeepStaTlbPins HumaDutStqWrite.
Module NpcDeepStaTlbLdArray.
Import ExLoadPort.
Definition pins i:=match i with
|14%nat=>Port (L 0 0 0) (L 20254 541 201) (L 20949 551 258) (L 21645 552 0) (L 22119 565 58) (L 22562 568 515) (L 362182 0 20) (L 362183 0 21)
|15%nat=>Port (L 0 0 0) (L 74595 541 565) (L 75185 554 157) (L 75793 555 0) (L 76388 566 36) (L 76983 568 744) (L 362260 0 98) (L 362261 0 99)
|16%nat=>Port (L 0 0 0) (L 114847 542 418) (L 115585 559 1) (L 116200 560 0) (L 116681 566 715) (L 117157 569 104) (L 362624 0 320) (L 362625 0 321)
|_=>Port (L 0 0 0) (L 158357 543 27) (L 158732 562 129) (L 159153 563 0) (L 159652 566 1130) (L 160167 569 303) (L 363176 0 872) (L 363180 0 876)
end.
Definition layout i:=let c:=pins i in
 proper 6 (entry (line1 i)) /\ drives (index7 c) 7 (PipelineEpochAccess.idx_expr (line1 i)) /\
 drives (allowed c) 1 (legal_index (id (index7 c))) /\
 drives (shifted c) 185 (ExLoadArray.port (id (index7 c))) /\
 drives (inner c) 185 (VExprCond (op (allowed c)) (op (shifted c)) (op (fill1 c))) /\
 drives (outer c) 185 (VExprCond (high (id (index7 c))) (op (inner c)) (op (fill2 c))) /\
 filler (fill1 c) /\ filler (fill2 c).
Lemma checked i:(14<=i<18)%nat -> layout i.
Proof.
 intro I. assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;
 vm_compute;repeat constructor;discriminate.
Qed.
Definition lane i:=nth (20-i)%nat NpcDeepStaTlbPins.lanes (NpcDeepStaTlbPins.Lane (L 0 0 0) (direct (L 0 0 0) 7) 0).
Definition row st i:=pick st 6 (entry (line1 i)).
End NpcDeepStaTlbLdArray.
