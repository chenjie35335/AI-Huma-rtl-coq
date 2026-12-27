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
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutArbBus.
From Huma Require Import HumaDutExMulCapture.
From Huma Require Import HumaDutStqFastTypeQBHeldFeedback.

Import ExMulCapture.
From Huma Require Import HumaDutPipelineWriteCache HumaDutPipelineWritePort
 HumaDutNpcDeepLdIqLsuPairs.
Import NpcDeepLdIqLsuPairs PipelineWriteCache PipelineWritePort.
From Huma Require Import HumaDutPipelineWriteReq.
Import PipelineWriteReq.
From Huma Require Import HumaDutPipelineWriteCause.

From Huma Require Import HumaDutPipelineWriteValid.
Import PipelineWriteValid StqFastTypeQBHeldFeedback.
From Huma Require Import HumaDutPipelineWriteAgain.
Module PipelineWriteFeedback.
Record pins:=R { request:link; fast:link; useNew:link; branch:link }.
Definition wires (i:nat):=match i with
 |14%nat=>R (L 177575 804 417) (L 177574 804 186) (L 177573 804 367) (L 177572 804 279)
 |15%nat=>R (L 177590 804 434) (L 177587 804 265) (L 177586 804 388) (L 177585 804 356)
 |16%nat=>R (L 177604 804 441) (L 177603 804 270) (L 177602 804 400) (L 177601 804 359)
 |_=>R (L 177619 812 690) (L 177618 811 331) (L 177617 812 374) (L 177616 811 421)
 end.
Definition layout i:=let p:=wires i in
 ArbBus.field order (Z.of_nat i-14) 1=Some (Some (direct (request p) 1)) /\
 drives (request p) 1 (VExprBinOp VBinLOr (op (fast p)) (op (useNew p))) /\
 drives (fast p) 1 (VExprBinOp VBinLOr (op (gate (row i))) (op (parked (row i)))) /\
 drives (useNew p) 1 (la (op (branch p)) (op (PipelineWriteAgain.retry (PipelineWriteAgain.wires i)))) /\
 atwidth (branch p) 1 /\ atwidth (PipelineWriteAgain.retry (PipelineWriteAgain.wires i)) 1.
Lemma verify i:(14<=i<18)%nat -> layout i.
Proof.
 intro I. assert (A:i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) by lia.
 destruct A as [->|[->|[->| ->]]];vm_compute;repeat constructor;discriminate.
Qed.
Definition current st i q:=busy st i=true /\ packet (word st (id (slot i))) q.
Definition delayed st i q:=waiting st i=true /\ packet (word st (id (saved i))) q.
Definition rejected st i q:=rewind st i=true /\ current st i q.
Definition launch before st i q:=flag before (id (send (row i)))=true /\ valid st i=true /\ address st i=q.
Lemma prior init env s j i q:
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat -> current (fst(s(S j))) i q ->
 (0<j)%nat /\ (launch (fst(s j)) (fst(s(S j))) i q \/ delayed (fst(s j)) i q \/ rejected (fst(s j)) i q).
Proof.
 intros L I [C P]. destruct (verify _ I) as (F&A&B&D&E&G).
 destruct (active _ _ _ _ _ _ _ L I F C P) as [J W]. split;[exact J|].
 destruct (PipelineWriteCause.accepted _ _ _ _ _ _ L I P) as [X|[K Y]];[now left|]. right.
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (flag (fst(s j)) (id (parked (row i)))) eqn:Q.
 - left;exact (conj (PipelineWriteAgain.park _ _ _ H I Q) Y).
 - right. destruct (checked _ I) as (_&_&_&_&_&M&_&_&R&_).
   destruct (split_or _ _ H _ _ _ A (width_of _ _ _ B) (width_of _ _ _ D) W) as [X|X].
   + destruct (split_or _ _ H _ _ _ B (width_of _ _ _ R) M X);congruence.
   + destruct (PipelineWriteAgain.replay _ _ _ H I (proj2 (high _ _ H _ _ _ D E G X))) as [V Z].
     exact (conj Z (conj V Y)).
Qed.
End PipelineWriteFeedback.
