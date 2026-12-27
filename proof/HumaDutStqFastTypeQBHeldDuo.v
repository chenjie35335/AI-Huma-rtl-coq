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

From Huma Require Import HumaDutMatchExtract HumaDutStqWrite HumaDutWbRobEnqueue
 HumaDutRobDoneEnqueue.

From Huma Require Import HumaDutWbRobNonzero.
From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutGprIqCount HumaDutGprOpIqRoute HumaDutGprIqLayout
 HumaDutGprIqDispatch HumaDutGprIqGrant.
From Huma Require Import HumaDutCsrPathRowHistory HumaDutCsrPathRowLaunch HumaDutCsrPathRowRead HumaDutCsrPathRowDispatch
 HumaDutCsrPathDispatch HumaDutCsrPathIq HumaDutCsrPathIqFf HumaDutRobDoneDispatch HumaDutGprOpIqTree HumaDutGprOpIqPacket.
From Huma Require Import HumaDutCsrPathRowIssue.

From Huma Require Import HumaDutStqFastTypeQBHeldPlace HumaDutStqFastTypeQBHeldPick.
Module StqFastTypeQBHeldDuo.
Import MatchExtract GprIqLayout WbRobRetained CsrPathRowLaunch CsrPathRowHistory CsrPathRowIssue.
Definition fits (s:nat->IFF) t m := (Z.to_nat (GprIqRank.rank (fst(s(S t))) m)<7)%nat.
Theorem issued init env s k l :
 DutTrace.legal init env s k -> (0<k)%nat -> (l<6)%nat -> flag (fst(s k)) (emit l)=true ->
 exists t m, fits s t m /\ route s t m k l /\ GprIqGrant.route s t m k (arg l) /\
  RobEnqueue.active (fst(s(S t))) m /\
  tag (fst(s k)) l=RobDispatch.index (fst(s(S t))) m /\
  (forall q,(S t<=q<k)%nat -> running env s q).
Proof.
 intros L K J E.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (CsrPathRowLaunch.selected _ _ _ H J E) as (i&I&A).
 pose proof (CsrPathRowRead.current _ _ _ _ H J I A) as Y.
 destruct (history _ _ _ _ _ L K I Y) as (t&B&F&R).
 pose proof (proj1 B) as T.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [e U].
 destruct (CsrPathRowDispatch.allocation _ _ _ U I F) as (p&P&W&V).
 destruct (CsrPathRowDispatch.recover _ _ _ U P V) as (m&M&O&G).
 assert (D:GprIqGrant.route s t m k (arg l)).
 { exists i,p,l. exact (conj B (conj J (conj eq_refl (conj O (conj W A))))). }
 exists t,m. split;[unfold fits;now rewrite <-G|]. split.
 - exists i. split;[exact (conj B (conj F A))|]. unfold GprIqDispatch.placed. now rewrite <- G.
 - split;[exact D|]. split;[exact M|]. split;[|exact R].
   destruct (CsrPathIq.traced _ _ _ _ _ _ _ L (fun q Q=>proj2 (proj2 (R q Q)))
      (GprIqGrant.select _ _ _ _ _ _ _ L D)) as (z&Own&C).
   pose proof (proj1 M) as X. rewrite (GprOpIqRoute.forwarded _ _ U _ _ X Own) in C.
   specialize (C CsrPathIqFf.Rob). cbn [CsrPathIqFf.start CsrPathIqFf.width] in C.
   rewrite GprOpIqPacket.low in C by lia.
   destruct (CsrPathDispatch.certify _ X) as (_&_&_&_&_&_&_&_&Pin&_).
   rewrite (extract _ _ 19 7 _ _ (GprOpIqTree.well_bus _ X) ltac:(lia) ltac:(lia)
    ltac:(rewrite (proj1 (GprOpIqTree.wires _ X));lia) Pin) in C.
   unfold cut in C. rewrite StqWrite.cut_zero in C by lia. exact C.
Qed.
Definition fresh (s:nat->IFF) k l :=
 let n:=Z.to_nat (tag (fst(s k)) l) in
 forall t i, entry s t k l i -> unallocated s (S(S t)) k n.
Theorem identify init env s j k n l :
 DutTrace.legal init env s j -> (0<k<=j)%nat -> (n<128)%nat -> (l<6)%nat ->
 flag (fst(s k)) (emit l)=true -> tag (fst(s k)) l=Z.of_nat n ->
 fresh s k l -> unallocated s k j n ->
 exists t m, WbRobNonzero.allocated_lane s j n t m /\ fits s t m /\ route s t m k l.
Proof.
 intros L K N J E X R U.
 destruct (issued _ _ _ _ _ (prefix _ _ _ _ k L (proj2 K)) (proj1 K) J E)
  as (t&m&P&[i [Z W]]&_&A&Y&_).
 pose proof (proj1 (proj1 Z)) as T.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d H].
 assert (V:WbRobEnqueue.targets (fst(s(S t))) n m) by exact (conj A (eq_trans (eq_sym Y) X)).
 destruct (WbRobEnqueue.selected _ _ _ _ H N V) as [B C].
 exists t,m. split;[|split;[exact P|];exists i;exact (conj Z W)].
 split;[|exact V]. split;[lia|]. split;[exact B|].
 specialize (R t i Z). rewrite X,Nat2Z.id in R.
 intros p Q. destruct (Nat.lt_ge_cases p k);[apply R|apply U];lia.
Qed.

Lemma same_row init env s j k p n l r :
 DutTrace.legal init env s j -> (0<k<=j)%nat -> (0<p<=j)%nat -> (n<128)%nat -> (l<6)%nat -> (r<6)%nat ->
 flag (fst(s k)) (emit l)=true -> tag (fst(s k)) l=Z.of_nat n ->
 flag (fst(s p)) (emit r)=true -> tag (fst(s p)) r=Z.of_nat n ->
 fresh s k l -> unallocated s k j n ->
 fresh s p r -> unallocated s p j n ->
 exists t m i, WbRobNonzero.allocated_lane s j n t m /\
   entry s t k l i /\ entry s t p r i.
Proof.
 intros L K P N B C E T F Y R U A D.
 destruct (identify _ _ _ _ _ _ _ L K N B E T R U) as (d&b&H&Fit&i&V&I).
 destruct (identify _ _ _ _ _ _ _ L P N C F Y A D) as (t&m&G&_&u&W&J).
 destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ L H G) as [-> ->].
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(pose proof (proj1 (proj1 G));lia))) as [w X].
 pose proof (StqFastTypeQBHeldPlace.unique _ _ X _ _ _ Fit
    (proj1 (proj2 (proj1 V))) (proj1 (proj2 (proj1 W))) I J) as Z.
 subst u. exists t,m,i. exact (conj G (conj V W)).
Qed.
Theorem simultaneous init env s k n l r :
 DutTrace.legal init env s k -> (0<k)%nat -> (n<128)%nat -> (l<6)%nat -> (r<6)%nat ->
 flag (fst(s k)) (emit l)=true -> tag (fst(s k)) l=Z.of_nat n ->
 flag (fst(s k)) (emit r)=true -> tag (fst(s k)) r=Z.of_nat n ->
 fresh s k l -> fresh s k r -> l=r.
Proof.
 intros L K N B C E X F Y R S0.
 destruct (same_row _ _ _ _ k k _ _ _ L ltac:(lia) ltac:(lia) N B C E X F Y R ltac:(intros u V;lia) S0 ltac:(intros u V;lia))
  as (t&m&i&_&V&W).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 exact (StqFastTypeQBHeldPick.unique _ _ H _ _ _ B C (proj1 (proj2 (proj1 V))) (proj2 (proj2 V)) (proj2 (proj2 W))).
Qed.
End StqFastTypeQBHeldDuo.
