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

From Huma Require Import HumaDutReadRoute HumaDutStqWrite HumaDutStqStaBare HumaDutStqStaRequest
 HumaDutStqStaResult.
Import StqStaRequest StqStaBare.

From Huma Require Import HumaDutNpcDeepStaTlbMode.
Import NpcDeepStaTlbMode.

Import HumaNative.

From Huma Require Import HumaDutNpcDeepLoadTlbPack HumaDutNpcDeepLoadTlbLane.
Import NpcDeepLoadTlbPack.

From Huma Require Import HumaDutNpcDeepLoadTlbReply HumaDutNpcDeepLoadTlbPort.
Import NpcDeepLoadTlbLane NpcDeepLoadTlbPort.

From Huma Require Import HumaDutNpcDeepLoadTlbConsumed HumaDutPtwNextDport HumaDutPtwNextAligned HumaDutArbKill HumaDutPtwNext.
From Huma Require Import HumaDutPipelineLoadPaMode.
Module NpcDeepLoadTlbChannel.
Import NpcDeepLoadTlbConsumed.
Definition channel i:=nth (i)%nat PtwDport.channels (PtwDport.Port idle idle idle idle idle idle idle).
Definition live i:=nth i [L 194907 104 625;L 24416 104 620;L 78724 104 621;L 118720 104 622] idle.
Definition refill i:=nth i [L 90501 571 0;L 91049 765 204;L 91595 786 9;L 92123 787 685] idle.
Definition record st i:=word st (id (PtwDport.result (channel i))).
Lemma links i:(i<4)%nat ->
 let c:=channel i in
 In c PtwDport.channels /\ atwidth (PipelineLoadPaMode.f (PipelineLoadPaMode.row (path_at i))) 1 /\
 drives (live i) 1 (VExprUniOp VUniNot (node 93919)) /\
 drives (PtwDport.enabled c) 1 (la (op (PipelineLoadPaMode.f (PipelineLoadPaMode.row (path_at i)))) (op (live i))) /\
 atwidth (refill i) 1 /\ atwidth (consumed i) 1 /\
 drives (PtwDport.bypass c) 1 (VExprBinOp VBinLOr (op (refill i)) (op (consumed i))).
Proof.
 intro I. split.
 - apply nth_In. change (i<7)%nat. lia.
 - destruct i as [|[|[|[|i]]]];try lia;vm_compute;repeat constructor;discriminate.
Qed.
Lemma enabled d st i:observed d st -> (i<4)%nat ->
 NpcDeepLoadTlbLane.valid st (path_at i) -> NpcDeepStaTlbMode.direct st=false ->
 flag st (id (PtwDport.enabled (channel i)))=true.
Proof.
 intros H I V M. destruct (links _ I) as (_&A&D&B&_).

 destruct (PipelineLoadPaMode.pins (path_at i) ltac:(unfold path_at;lia)) as (X1&Y1&Z1&U1&A1&B1&C1&E1&P&G1&_).
 unfold NpcDeepLoadTlbLane.valid in V. rewrite (PipelineLoadPaMode.conjunction _ _ H _ _ _ X1 A1 B1),
 (PipelineLoadPaMode.conjunction _ _ H _ _ _ Y1 C1 E1),(PipelineLoadPaMode.conjunction _ _ H _ _ _ Z1 P G1) in V.
 pose proof (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ V)))))) as T.

 pose proof (ArbKill.invert _ _ H _ _ _ _ _ D (StqWrite.flagbit _ _ H bare (proj1 StqStaBare.checked))) as E.
 rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ B (tap_bit _ _ H _ _ _ A) E)).
 change (flag st (id (PipelineLoadPaMode.f (PipelineLoadPaMode.row (path_at i))) )=true) in T.
 rewrite T,(StqStaResult.bare_eq _ _ H),(privilege _ _ H),M. reflexivity.
Qed.
Theorem direct d st i:observed d st -> routed d st -> (i<4)%nat ->
 NpcDeepLoadTlbLane.valid st (path_at i) -> NpcDeepStaTlbMode.direct st=false -> cached st i=false ->
 record st i=PtwAligned.packet st false.
Proof.
 intros H U I V M K. destruct (links _ I) as (T&_&_&_&A&B&D).
 unfold record. rewrite (PtwDport.drive _ _ _ H U T (enabled _ _ _ H I V M)).
 unfold PtwDport.payload.
 rewrite (ReadRoute.bit_value _ _ _ _ (PtwNext.lor _ _ H _ _ _ _ _ _ _ D
    (tap_bit _ _ H _ _ _ A) (tap_bit _ _ H _ _ _ B))),(seen _ _ _ H U I V M K),orb_true_r. reflexivity.
Qed.
End NpcDeepLoadTlbChannel.

