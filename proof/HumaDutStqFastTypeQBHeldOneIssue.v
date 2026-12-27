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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import LoadLogic ReadZero.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutGprIqStage.
From Huma Require Import HumaDutCsrPathRowLaunch HumaDutCsrPathRowRead.
From Huma Require Import HumaDutCsrPathRowIssue.

From Huma Require Import HumaDutCsrPathRowFf HumaDutCsrPathRowReady HumaDutPipelineCell
 HumaDutStqFastTypeQBHeldDuo HumaDutStqFastTypeQBHeldClear.
Module StqFastTypeQBHeldOneIssue.
Import CsrPathRowReady CsrPathRowLaunch CsrPathRowIssue WbRobRetained.
Lemma retained init env s k p i : DutTrace.legal init env s p -> (k<p)%nat -> (i<64)%nat ->
 live (fst(s p)) i=true ->
 (forall q,(k<=q<p)%nat -> GprIqStage.active (fst(s q)) i=false) ->
 flag (fst(s k)) (id (CsrPathRowFf.keep (CsrPathRowFf.state i)))=true.
Proof.
 induction p as [|p IH];intros L K I V R;[lia|].
 destruct (PipelineCell.retained _ _ _ _ _ _ _ _ _ _ _ _ _ L
  (proj1 (GprIqStage.verified _ I)) (CsrPathRowFf.ports _ I) V (R p ltac:(lia))) as [Y [X _]].
 destruct (Nat.eq_dec k p) as [->|N];[exact X|].
 exact (IH (DutEdge.previous _ _ _ _ L) ltac:(lia) I Y (fun q B=>R q ltac:(lia))).
Qed.
Lemma earlier init env s k p l r t i :
 DutTrace.legal init env s p -> (k<p)%nat -> (l<6)%nat -> (r<6)%nat ->
 flag (fst(s k)) (emit l)=true -> entry s t k l i -> entry s t p r i -> False.
Proof.
 intros L K B C E [[T [I _]] [_ X]] [[_ [_ R]] [_ Y]].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ k L ltac:(lia))) as [e U].
 pose proof (CsrPathRowRead.current _ _ _ _ H C I Y) as V.
 pose proof (retained _ _ _ k _ _ L K I V (fun q W=>R q ltac:(lia))) as Z.
 rewrite (StqFastTypeQBHeldClear.clear_set _ _ _ _ U B I E X) in Z. discriminate.
Qed.
Definition emission (s:nat->IFF) j n k l :=
 (0<k<=j)%nat /\ (l<6)%nat /\ flag (fst(s k)) (emit l)=true /\ tag (fst(s k)) l=Z.of_nat n /\
 fresh s k l /\ unallocated s k j n.
Theorem unique init env s j n k l p r :
 DutTrace.legal init env s j -> (n<128)%nat ->
 emission s j n k l -> emission s j n p r -> k=p /\ l=r.
Proof.
 intros L N [K [B [E [T [U A]]]]] [P [C [F [Y [V D]]]]].
 destruct (StqFastTypeQBHeldDuo.same_row _ _ _ _ _ _ _ _ _ L K P N B C E T F Y U A V D)
  as (t&m&i&_&X&W).
 destruct (Nat.lt_trichotomy k p) as [Z|[Z|Z]].
 - contradiction (earlier _ _ _ _ _ _ _ _ _ (prefix _ _ _ _ p L (proj2 P)) Z B C E X W).
 - subst p. split;[reflexivity|]. exact (StqFastTypeQBHeldDuo.simultaneous _ _ _ _ _
     _ _ (prefix _ _ _ _ k L (proj2 K)) (proj1 K) N B C E T F Y U V).
 - contradiction (earlier _ _ _ _ _ _ _ _ _ (prefix _ _ _ _ k L (proj2 K)) Z C B F W X).
Qed.
End StqFastTypeQBHeldOneIssue.
