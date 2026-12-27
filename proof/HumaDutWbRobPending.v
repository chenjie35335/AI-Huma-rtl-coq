From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutWbRob HumaDutWbRobSelect HumaDutWbRobStep HumaDutWbRobMask
 HumaDutWbRobBank0 HumaDutWbRobBank1 HumaDutWbRobBank2 HumaDutWbRobBank3
 HumaDutWbRobBank4 HumaDutWbRobBank5 HumaDutWbRobBank6 HumaDutWbRobBank7 HumaDutRobDoneIndex.
Module WbRobPending.
Import WbRob WbRobMask WbRobStep.
Local Notation net := (row_at cells).
Definition rows := (bank0 ++ bank1 ++ bank2 ++ bank3 ++ bank4 ++ bank5 ++ bank6 ++ bank7)%list.
Lemma append n xs ys :
  table net n xs -> table net (n+List.length xs) ys -> table net n (xs ++ ys)%list.
Proof.
  revert n. induction xs as [|x xs IH];intros n A B.
  - rewrite Nat.add_0_r in B. exact B.
  - cbn [List.length] in B. rewrite Nat.add_succ_r in B. destruct A as [C D].
    exact (conj C (IH (S n) D B)).
Qed.
Lemma all_rows : table net O rows.
Proof.
  unfold rows.
  apply append;[exact bank0_checked|]. apply append;[exact bank1_checked|].
  apply append;[exact bank2_checked|]. apply append;[exact bank3_checked|].
  apply append;[exact bank4_checked|]. apply append;[exact bank5_checked|].
  apply append;[exact bank6_checked|exact bank7_checked].
Qed.
Lemma at_n n xs i r :
  table net n xs -> nth_error xs i = Some r -> checked net (n+i) r.
Proof.
  revert n i. induction xs as [|x xs IH];intros n [|i] A R;try discriminate.
  - injection R as ->. rewrite Nat.add_0_r. exact (proj1 A).
  - rewrite Nat.add_succ_r. exact (IH (S n) i (proj2 A) R).
Qed.
Definition entry n := nth n rows
  (let x := L 0 0 0 in Row (Seed x (Low4 x x x x)) []).
Lemma physical n : (n<128)%nat -> checked net n (entry n).
Proof. intro N. exact (at_n O rows n _ all_rows (nth_error_nth' rows (let x := L 0 0 0 in Row (Seed x (Low4 x x x x)) []) N)). Qed.
Fixpoint final_node src ss :=
  match ss with [] => src | s::ts => final_node (Next (out s)) ts end.
Definition endpoint n := final_node (Start (init (entry n))) (stages (entry n)).
Definition residual st n := pending st (endpoint n).
Definition any_hit st n := existsb (fun w => flag st (sel w n)) (rev winners).
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Lemma run k src ws ss n :
  (n<128)%nat -> ready src -> chain net n k src ws ss ->
  incl ws winners -> (k + List.length ws <= 6)%nat ->
  pending st (final_node src ss) =
  if existsb (fun w => flag st (sel w n)) ws then Z.land (pending st src) 6 else pending st src.
Proof.
  revert k src ss. induction ws as [|w ws IH];intros k src [|s ss] N R C W B;
    try contradiction;[reflexivity|].
  destruct C as [P C]. cbn [List.length] in B.
  destruct (step _ _ H _ _ _ _ _ P (W _ (or_introl eq_refl)) N ltac:(lia) R) as [A E].
  cbn [final_node existsb].
  rewrite (IH (S k) _ _ N A C (fun x I => W x (or_intror I)) ltac:(lia)), E.
  destruct (flag st (sel w n));[|reflexivity].
  destruct (existsb _ _);[rewrite <- Z.land_assoc,Z.land_diag|];reflexivity.
Qed.
Theorem exact_mask n : (n<128)%nat ->
  residual st n = if any_hit st n then Z.land (RobIndex.phy_pending st n) 6 else RobIndex.phy_pending st n.
Proof.
  intro N. destruct (physical _ N) as [[E [A B]] C].
  assert (W:incl (rev winners) winners) by (intros w I;now apply in_rev).
  unfold residual,endpoint. rewrite (run O (Start (init (entry n))) (rev winners) _ n N (conj A B) C W ltac:(cbn;lia)).
  cbn [pending]. rewrite E. reflexivity.
Qed.
End Run.
Theorem on_trace start env snapshots j w l r a :
  DutTrace.legal start env snapshots (S j) ->
  In (w,(l,r)) mapping ->
  let st := fst (snapshots j) in let after := fst (snapshots (S j)) in
  let n := Z.to_nat (rob_idx st w) in
  Arb.hit after a (fst l) = true ->
  regtag st w = a /\
  word after (id (Arb.payload (fst l))) = ArbInteger.result st r /\
  (n<128)%nat /\ residual st n = Z.land (RobIndex.phy_pending st n) 6.
Proof.
  intros L M st after n Hit.
  destruct (WbRobSelect.on_trace _ _ _ _ _ _ _ _ L M Hit) as (A & B & I & Y & _).
  fold st in I,Y. assert (N : (n<128)%nat) by (unfold n;lia).
  refine (conj A (conj B (conj N _))).
  destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
  rewrite (exact_mask d st H _ N).
  assert (Q:any_hit st n = true).
  { apply existsb_exists. exists w. split.
    - apply in_rev. exact (in_combine_l _ _ _ _ M).
    - unfold sel,index,n. rewrite Z2Nat.id by lia. exact Y. }
  now rewrite Q.
Qed.
End WbRobPending.
