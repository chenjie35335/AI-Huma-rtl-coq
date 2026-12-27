From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutPipelineWriteSpell HumaDutStqFastTypeQPlain.
Import PipelineWriteSpell.

From Huma Require Import HumaDutNpcDeepLdFlush.

From Huma Require Import HumaDutPipelineRetryKept.

From Huma Require Import HumaDutPipelineRetryWho HumaDutPipelineRetryDescent
 HumaDutPipelineRetryBank.

From Huma Require Import HumaDutPipelineWriteStart.
Import PipelineWriteStart.

From Huma Require Import HumaDutPipelineWriteQuota.
Import PipelineWriteQuota.

From Huma Require Import HumaDutPipelineWriteOlder.
Module PipelineWritePeriod.
Import PipelineWriteOlder.
Definition due (s:nat->IFF) u q j i:=
 PipelineRetryWho.hazard (fst(s j)) (fst(s(S j))) i \/
 (PipelineRetryDescent.incoming (fst(s j)) (fst(s(S j))) i /\ ((i=17%nat /\ traffic s j) \/ sent s u q j i)).
Definition period (s:nat->IFF) u q a i:=
 forall j,(u+i<=j+12 /\ j<=a+5)%nat ->
 exists t l,(u<=t<j /\ 14<=l<=i /\ j+l<=t+i+2)%nat /\ due s u q t l.
Theorem required init env s h q i k p u a:DutTrace.legal init env s h ->
 StqFastTypeQPlain.no_atomic s h -> (14<=i<18 /\ k<=u /\ a+5<p<=h)%nat ->
 PipelineWriteSpell.blocked env s i q k p -> flag (fst(s u)) 236994=true ->
 NpcDeepLdFlush.killed (fst(s u)) q=true -> first s u a -> period s u q a i.
Proof.
 intros L N T [B [_ [_ X]]] G K D j J. pose proof (proj1 B) as Z.
 pose proof (WbRobRetained.prefix _ _ _ _ j L ltac:(lia)) as H.
 pose proof (PipelineRetryKept.kept _ _ _ _ i q H ltac:(lia) ltac:(lia) (proj1 (X j ltac:(lia)))) as V.
 destruct (PipelineRetryDescent.descend _ _ _ _ i H ltac:(lia) ltac:(lia) V) as (t&l&E).
 destruct (PipelineRetryDescent.witness _ _ _ _ _ E ltac:(lia)) as [U W].
 exists t,l. split;[lia|].
 destruct W as [W|W].
 - right. split;[exact W|].
   exact (inject _ _ _ _ u a q L N G (proj2 (X (S u) ltac:(lia))) D K t l
    ltac:(lia) ltac:(lia) (proj2 (X (S t) ltac:(lia))) (proj1 W)).
 - left. destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ t H ltac:(lia))) as [d M].
   exact (conj W (PipelineRetryBank.matching _ _ M l ltac:(lia) (proj1 (proj2 W)))).
Qed.
End PipelineWritePeriod.
