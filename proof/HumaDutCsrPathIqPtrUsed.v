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
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import LoadLogic ReadZero.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutTrapLogic HumaDutReadRoute.

From Huma Require Import HumaDutCsrPathFreeReq.
From Huma Require Import HumaDutCsrPathFreeFire.

From Huma Require Import HumaDutSpecMap.

From Huma Require Import HumaDutCsrPathOldLookup HumaDutCsrPathOldTree HumaDutStateNextInput.

From Huma Require Import HumaDutGuard HumaNative.
From Huma Require Import HumaDutCsrPathIqVersionWriter.
From Huma Require Import HumaDutCsrPathFreeClaim.

From Huma Require Import HumaDutCsrPathMarkerOrigin HumaDutWbRobNonzero.

From Huma Require Import HumaDutCsrPathIqOnceRank HumaDutCsrPathFreeReq HumaDutCsrPathFreeFire.

From Huma Require Import HumaDutCsrPathIqCommit HumaDutWbRobNonzero.
Module CsrPathIqPtrUsed.
Import CsrPathFreeFire CsrPathFreeReq CsrPathFreeClaim CsrPathIqVersionWriter WbRobRetained.
Lemma permits d st i:observed d st -> (i<8)%nat ->
 used st i=(SpecMap.hit st (CsrPathOldLookup.rd st i) i && negb (StateNextInput.elim st i)).
Proof.
 intros H I. destruct (CsrPathFreeFire.wires _ I) as (_&_&S&D).
 destruct (network _ I) as (_&_&_&_&T&_).
 pose proof (tap_bit _ _ H _ _ _ (proj1 (proj2 (StateNextInput.ports_ok _ I)))) as Y.
 assert (F:PhysicalGuard.read d st (fresh i) (negb (StateNextInput.elim st i))).
 { apply (compute _ _ H _ _ _ _ _ _ T). unfold ev,inv,RV.resize,RV.cast,node.
   cbn [evalExpr]. unfold PhysicalGuard.read in Y. rewrite Y.
   unfold StateNextInput.elim. destruct (flag _ _);reflexivity. }
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ S)) as W.
 pose proof (ReadRoute.bit_value _ _ _ _ (TrapLogic.band _ _ H _ _ _ _ _ _ _ D W F)) as Eq.
 assert (K:id (SpecMap.dest i)=id (CsrPathOldTree.addr i) /\ id (SpecMap.enable i)=id (ratlink i)).
 { do 8 (destruct i;[split;reflexivity|]);lia. }
 unfold SpecMap.hit,CsrPathOldLookup.rd. rewrite (proj1 K),(proj2 K),Z.eqb_refl,andb_true_r. exact Eq.
Qed.
Lemma fresh init env s j i:DutTrace.legal init env s j -> (0<j)%nat -> (i<8)%nat ->
 alloc (fst(s j)) i=true -> exists p m,writer env s j i p m /\ used (fst(s p)) m=true.
Proof.
 destruct j as [|j];[lia|]. intros L J I E.
 destruct (CsrPathMarkerOrigin.assigned _ _ _ _ _ L I E) as (p&a&q&Y&B&D&_).
 destruct (CsrPathIqOnceRank.granted _ _ _ _ _ p a L J I E ltac:(eexists;exact D))
    as (_&_&l&k&M&K&W&_).
 destruct D as (t&m&h&A&[G [P [Q [[V [Z R]] H]]]]&_).
 pose proof W as (t0&r&W0&_). destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ L W0 A) as [_ ->].
 exists p,m. split;[exact W|].
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ p L ltac:(lia))) as [d O].
 rewrite (permits _ _ _ O M),R,andb_true_r.
 pose proof (proj1 (proj1 A)) as Time.
 exact (CsrPathIqCommit.assigned _ _ _ t m p (prefix _ _ _ _ (S t) L ltac:(lia))
   (proj1 (proj2 A)) (conj G (conj P (conj Q (conj V (conj Z H)))))).
Qed.
End CsrPathIqPtrUsed.
