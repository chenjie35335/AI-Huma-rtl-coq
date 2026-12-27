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

From Huma Require Import HumaDutNpcDeepStaTlbSv32 HumaDutNpcDeepStaTlbLane HumaDutNpcDeepStaTlbPort
 HumaDutStqStaMode HumaDutWalkNext HumaDutPipelineStorePhysical HumaDutPtwNextRefFault.
Import NpcDeepStaTlbSv32 NpcDeepStaTlbLane NpcDeepStaTlbPort.

From Huma Require Import HumaDutNpcDeepStaTlbMap HumaDutNpcDeepStaTlbStore HumaDutNpcDeepStaTlbPte
 HumaDutNpcDeepStaTlbChannel HumaDutPtwNextDport HumaDutPtwNextDrobHistory HumaDutStqFastTypeQBPayload
 HumaDutStqFastTypeQBPayloadAge HumaDutStqStaStage HumaDutPtwDataPermit HumaDutPtwDataFlags
 HumaDutPtwNextRefFault HumaWalkChecker HumaDutPipelineStoreReport HumaDutPipelineSv32Store
 HumaDutSlots HumaDutMatchPath HumaDutEdge.
Module NpcDeepStaTlbRecord.
Import NpcDeepStaTlbMap NpcDeepStaTlbStore StqFastTypeQBPayload StqFastTypeQBPayloadAge.
Definition origin s j i k n:=PtwDrobHistory.origin s j i k (id (PtwDport.result (NpcDeepStaTlbChannel.channel n))).
Lemma descends r y p sr:PtwDataPermit.pair r y p sr true=true ->
 HumaWalkChecker.dut_descend r=PtwRefFault.table r.
Proof.
 intro V. destruct (PtwRefFault.table r) eqn:T.
 - unfold PtwRefFault.table in T. rewrite !andb_true_iff in T. tauto.
 - pose proof (proj2 (PipelineStorePhysical.pick _ _ _ _ V) T) as Y.
   unfold PtwDataFlags.leaf in Y. unfold HumaWalkChecker.dut_descend.
   destruct (Z.testbit r 1),(Z.testbit r 3);rewrite ?andb_false_r in *;try reflexivity;discriminate Y.
Qed.
Lemma leaf_of old i st n:
 PipelineSv32Store.permit old i=true -> StqStaMode.direct old=false ->
 NpcDeepStaTlbPte.carries st n (WalkNext.data old i) -> leaf old i st n.
Proof.
 unfold PipelineSv32Store.permit. intros V D. rewrite D in V.
 unfold NpcDeepStaTlbPte.carries,leaf,root,child. cbv zeta.
 rewrite (descends _ _ _ _ V).
 destruct (PtwRefFault.table _);cbn [negb];tauto.
Qed.
Definition access (s:nat->IFF) j i k n:=
 let old:=fst(s j) in let st:=fst(s k) in
 StqStaMode.direct st=StqStaMode.direct old /\
 (StqStaMode.direct old=false -> leaf old i st n \/ (cached st n=false /\ origin s j i k n)).
Definition inputs env s j i:=
 forall a b,span env s j i a b ->
 forall m p,last (sta env s j i) a j m p -> StqStaStage.member_port p ->
 trigger env s m p -> links s j i m p ->
 forall k n,(S m<=k<j)%nat -> selected env s j i k n ->
 match_va env s j k n /\ access s j i k n.
Lemma walk init env s j i k n:DutTrace.legal init env s j -> (i<8)%nat -> (0<k<j)%nat ->
 (n<3)%nat -> NpcDeepStaTlbMode.valid (fst(s k)) (path_at n) ->
 PipelineSv32Store.permit (fst(s j)) i=true -> access s j i k n ->
 aligned (fst(s j)) i (fst(s k)) n.
Proof.
 intros L I R N V P [D A]. split;[exact D|]. intro X. destruct (A X) as [Z|[C O]];[exact Z|].
 apply (leaf_of _ _ _ _ P X).
 rewrite (PtwDrobHistory.delivered _ _ _ _ _ _ _ L I O).
 destruct k as [|k];[lia|]. refine (NpcDeepStaTlbPte.from_walk _ _ _ k n (MatchPath.earlier _ _ _ _ (S k) L ltac:(lia)) N V _ C).
 rewrite mode,D. exact X.
Qed.
Theorem reduce init env s j:
 DutTrace.legal init env s (S j) -> PipelineStoreReport.safe env s j ->
 let i:=Slots.slot (env (S j)) in inputs env s j i -> NpcDeepStaTlbStore.inputs env s j i.
Proof.
 intros L [_ [_ P]] i D a b B m p A U T X k n R Y.
 destruct (D a b B m p A U T X k n R Y) as [G W].
 split;[exact G|]. destruct Y as (N&_&V&_).
 exact (walk _ _ _ _ i k n (DutEdge.previous _ _ _ _ L) (proj1 (Slots.on_trace _ _ _ _ L)) ltac:(lia) N V P W).
Qed.
End NpcDeepStaTlbRecord.
