From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.

Import ReadZero.

From Huma Require Import HumaDutTrace HumaDutEdge.

From Huma Require Import HumaDutNpcDeepStaTlbMode.
Import NpcDeepStaTlbMode.

Import HumaNative.

From Huma Require Import HumaDutNpcDeepLoadTlbSv32 HumaDutNpcDeepLoadTlbLane HumaDutNpcDeepLoadTlbPort
 HumaDutStqStaMode HumaDutWalkNext HumaDutPipelineStorePhysical HumaDutPipelineLoadPhysical HumaDutPtwNextRefFault.
Import NpcDeepLoadTlbSv32 NpcDeepLoadTlbLane NpcDeepLoadTlbPort.

From Huma Require Import HumaDutNpcDeepLoadTlbMap HumaDutNpcDeepLoadTlbPte
 HumaDutNpcDeepLoadTlbChannel HumaDutPtwNextDport HumaDutPtwNextDrobHistory HumaDutStqFastTypeQBPayload
 HumaDutStqFastTypeQBPayloadAge HumaDutStqStaStage HumaDutPtwDataPermit HumaDutPtwDataFlags
 HumaDutPtwNextRefFault HumaWalkChecker HumaDutPipelineStoreReport HumaDutPipelineSv32Load
 HumaDutSlots HumaDutMatchPath HumaDutEdge.
From Huma Require Import HumaDutNpcDeepLoadTlbForward HumaDutNpcDeepLoadTlbRefill HumaDutExLoadMux HumaDutLoadCore HumaDutReadZero HumaDutNpcDeepLoadTlbReply HumaDutPipelineLoadPaMode.
Module NpcDeepLoadTlbRecord.
Import NpcDeepLoadTlbMap NpcDeepLoadTlbRefill.
Definition origin s j i k n:=PtwDrobHistory.origin s j i k (id (PtwDport.result (NpcDeepLoadTlbChannel.channel n))).
Lemma descends r y p sr:PtwDataPermit.pair r y p sr false=true ->
 HumaWalkChecker.dut_descend r=PtwRefFault.table r.
Proof.
 intro V. destruct (PtwRefFault.table r) eqn:T.
 - unfold PtwRefFault.table in T. rewrite !andb_true_iff in T. tauto.
 - pose proof (proj2 (PipelineLoadPhysical.pick _ _ _ _ V) T) as Y.
   unfold PtwDataFlags.leaf in Y. unfold HumaWalkChecker.dut_descend.
   destruct (Z.testbit r 1),(Z.testbit r 3);rewrite ?andb_false_r in *;try reflexivity;discriminate Y.
Qed.
Lemma leaf_of old i st n:
 PipelineSv32Load.permit old i=true -> StqStaMode.direct old=false ->
 payload st n (WalkNext.data old i) -> leaf old i st n.
Proof.
 unfold PipelineSv32Load.permit. intros V D. rewrite D in V.
 unfold payload,leaf,root,child. cbv zeta.
 rewrite (descends _ _ _ _ V).
 destruct (PtwRefFault.table _);cbn [negb];tauto.
Qed.
Theorem translated init env s j i k n v:DutTrace.legal init env s j -> (i<8)%nat -> (0<k<j)%nat ->
 (n<4)%nat -> NpcDeepLoadTlbLane.valid (fst(s k)) (path_at n) ->
 PipelineSv32Load.permit (fst(s j)) i=true -> StqStaMode.direct (fst(s j))=false ->
 StqStaMode.direct (fst(s k))=false -> PipelineLoadPaMode.virt (fst(s k)) (path_at n)=v ->
 origin s j i k n ->
 addr (fst(s k)) (path_at n)=PipelineStorePhysical.compose (fst(s j)) i v.
Proof.
 intros L I R N V P F D X O. destruct k as [|k];[lia|].
 pose proof (MatchPath.earlier _ _ _ _ (S k) L ltac:(lia)) as J.
 destruct (ExLoadMux.frame _ _ _ _ J) as [d [H U]].
 assert (M:NpcDeepStaTlbMode.direct (fst(s(S k)))=false) by (rewrite mode;exact D).
 rewrite (proj2(proj2(proj2(NpcDeepLoadTlbReply.accepted _ _ _ H U N V M)))).
 pose proof (computed _ _ _ _ H U N V X) as C. rewrite M in C. rewrite C.
 apply match_pa. split;[rewrite D,F;reflexivity|]. intro _F. apply (leaf_of _ _ _ _ P F).
 rewrite (PtwDrobHistory.delivered _ _ _ _ _ _ _ L I O).
 change (payload (fst(s(S k))) n (NpcDeepLoadTlbChannel.record (fst(s(S k))) n)).
 destruct (cached (fst(s(S k))) n) eqn:Z.
 - destruct (LoadLogic.flag (fst(s(S k))) (ReadZero.id (PtwDport.bypass(NpcDeepLoadTlbChannel.channel n)))) eqn:B.
   + destruct (NpcDeepLoadTlbForward.forwarded _ _ _ H U N V M Z B) as (Q&G0&W0&X0&Y0).
     rewrite W0. exact (actual _ _ _ _ _ _ J Q G0 Z X0 Y0).
   + exact (from_table _ _ _ _ _ J ltac:(lia) N V M Z B).
 - exact (proj2 (NpcDeepLoadTlbPte.from_walk _ _ _ _ _ J N V M Z)).
Qed.
End NpcDeepLoadTlbRecord.
