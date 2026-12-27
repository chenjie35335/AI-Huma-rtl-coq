From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutStq HumaDutRobDoneTally HumaDutRobDoneDispatch
 HumaDutRobDoneBankMap HumaDutRobDoneBank HumaDutRobDoneEnqueue HumaDutRobDoneOccupancy
 HumaDutRobDonePhysical HumaDutRobDoneProgress HumaDutRobDoneCapacity.
Module RobAllocation.
Import RobBank.
Definition fire st n := flag st (Stq.id (RobBankMap.enable (n mod 8) (n/8))).
Section Circuit.
Variables d st:State.
Hypothesis H : observed d st.
Lemma match_lane b i : hit st b i=true <->
  RobTally.take st i=true /\ RobDispatch.index st i mod 8 = Z.of_nat b.
Proof. unfold hit. now rewrite andb_true_iff,Z.eqb_eq. Qed.
Lemma choice_hit b n i : (n<=8)%nat ->
  (choice st b n=Some i <-> (i<n)%nat /\ hit st b i=true).
Proof.
  intro N. induction n as [|n IH].
  - split;[discriminate|intros;lia].
  - cbn [choice]. destruct (hit st b n) eqn:T.
    + split.
      * intro Q. inversion Q;subst. auto.
      * intros [I X]. destruct (Nat.eq_dec i n) as [->|A];[reflexivity|].
        destruct (proj1 (match_lane _ _) X) as [U V].
        destruct (proj1 (match_lane _ _) T) as [W Y].
        exfalso. apply (RobEnqueue.different_bank d st H i n
          ltac:(split;[lia|exact U]) ltac:(split;[lia|exact W]) ltac:(lia)). congruence.
    + rewrite (IH ltac:(lia)). split;intros [I X];split;try assumption;try lia.
      destruct (Nat.eq_dec i n); [subst;congruence|lia].
Qed.
Lemma exact_lane n : (n<128)%nat ->
  (fire st n = true <->
    exists i, RobEnqueue.active st i /\ RobDispatch.index st i = Z.of_nat n).
Proof.
  intro N. assert (B:(n mod 8<8)%nat) by (apply Nat.mod_upper_bound;lia).
  assert (L:(n/8<16)%nat) by (apply Nat.div_lt_upper_bound;lia).
  unfold fire. rewrite (enabled d st H _ _ B L),andb_true_iff,Z.eqb_eq. split.
  - destruct (choice st (n mod 8) 8) as [i|] eqn:C;[|intros [F _];discriminate].
    intros [_ Q]. apply (proj1 (choice_hit (n mod 8) 8 i ltac:(lia))) in C.
    destruct C as [I T]. destruct (proj1 (match_lane _ _) T) as [U V].
    exists i. split;[exact (conj I U)|].
    change (RobDispatch.index st i/8 = Z.of_nat (n/8)) in Q.
    rewrite Nat2Z.inj_div in Q. rewrite Nat2Z.inj_mod in V.
    pose proof (Z.div_mod (RobDispatch.index st i) 8 ltac:(lia)).
    pose proof (Z.div_mod (Z.of_nat n) 8 ltac:(lia)). lia.
  - intros [i [[I T] X]].
    assert (C:choice st (n mod 8) 8 = Some i).
    { apply (proj2 (choice_hit (n mod 8) 8 _ ltac:(lia))). split; [exact I|].
      apply match_lane. split; [exact T|]. now rewrite X,Nat2Z.inj_mod. }
    rewrite C. split; [reflexivity|]. cbn [selected]. unfold high.
    now rewrite X,Nat2Z.inj_div.
Qed.
Theorem interval n : (n<128)%nat ->
  (fire st n = true <-> exists r, 0<=r<RobOccupancy.incoming st /\
    RobEnqueue.target st r=Z.of_nat n).
Proof. intro N. rewrite (exact_lane _ N). exact (RobEnqueue.image d st H _). Qed.
Lemma occupied n i : RobCapacity.valid st -> RobCapacity.bounded st -> (n<128)%nat ->
  0<=i<Done.count st -> RobProgress.address st i=Z.of_nat n -> fire st n=false.
Proof.
  intros V C N I A. unfold RobCapacity.bounded in C.
  destruct (fire st n) eqn:F;[|reflexivity].
  destruct (proj1 (interval _ N) F) as [r [R E]].
  exfalso. apply (RobProgress.distinct st i (Done.count st+r) ltac:(lia) ltac:(lia)).
  exact (eq_trans A (eq_sym E)).
Qed.
End Circuit.
Theorem event start env snapshots j i :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots j) in Priority.event (env j) (env (S j)) st i ->
  forall k, (k<=i)%nat -> fire st (RobPhysical.index st k)=false.
Proof.
  intros L st V k K. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
  destruct (proj1 (RobProgress.event _ _ _ _ _ L V)) as [P [A [B [I _]]]].
  fold st in P,A,B,I.
  apply (occupied d st H _ (Z.of_nat k) A B).
  - exact (proj1 (proj2 (proj2 (proj2 P)) k K)).
  - unfold RobCapacity.bounded in B. lia.
  - symmetry. exact (RobProgress.index _ _).
Qed.
End RobAllocation.
