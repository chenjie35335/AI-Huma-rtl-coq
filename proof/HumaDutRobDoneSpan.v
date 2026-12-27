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
From Huma Require Import HumaDutRobDoneThermo HumaDutRobDonePort.
Module RobSpan.
Definition fire m i := Z.testbit m (Z.of_nat i).
Definition last m i := fire m i && negb (fire m (S i)).
Fixpoint scan m (n:nat) : nat :=
  match n with
  | O => O
  | S k => if last m k then S k else scan m k
  end.
Definition length m := if fire m 7 then 8%nat else scan m 7.
Definition count st := length (word st 58583%Z).
Definition ordered m := RobPort.each 7 (fun k => negb (fire m (S k)) || fire m k).
Lemma table : RobPort.each 256 (fun u =>
  let m := Z.of_nat u in negb (ordered m) ||
  (Nat.leb (length m) 8 &&
    RobPort.each 8 (fun k => Bool.eqb (fire m k) (Nat.ltb k (length m))))) = true.
Proof. vm_compute;reflexivity. Qed.
Lemma enabled st i : EdgeRetire.rob_valid st i = 1 <-> fire (word st 58583%Z) i = true.
Proof.
  unfold EdgeRetire.rob_valid,fire. now rewrite <- Z.eqb_eq,Reclaim.extract by lia.
Qed.
Lemma thermometer d st : observed d st -> ordered (word st 58583%Z) = true.
Proof.
  intro H. apply forallb_forall. intros k K. apply in_seq in K.
  destruct (fire (word st 58583%Z) (S k)) eqn:E;[|reflexivity].
  change (fire (word st 58583%Z) k=true). apply enabled.
  exact (RobThermo.ordered d st H (S k) k ltac:(lia) ltac:(lia) (proj2 (enabled _ _) E)).
Qed.
Theorem spec d st : observed d st ->
  (count st <= 8)%nat /\ forall i, EdgeRetire.rob_valid st i = 1 <-> (i<count st)%nat.
Proof.
  intro H.
  pose proof (proj1 (good_tap d st H 8 (Tap 58583 8 None 296 549) ltac:(lia)
    ltac:(vm_compute;auto))) as B.
  change (0<=word st 58583%Z<256) in B.
  pose proof (RobPort.each_apply _ _ table (Z.to_nat (word st 58583%Z)) ltac:(lia)) as T.
  cbv beta zeta in T. rewrite Z2Nat.id, (thermometer d st H) in T by lia.
  cbn [negb orb] in T. apply andb_true_iff in T as [N E]. apply Nat.leb_le in N.
  unfold count. split; [exact N|]. intro i. rewrite enabled.
  destruct (Nat.lt_ge_cases i 8) as [I|I].
  - rewrite (proj1 (Bool.eqb_true_iff _ _) (RobPort.each_apply _ _ E i I)). apply Nat.ltb_lt.
  - unfold fire at 1. rewrite <- (Z.mod_small _ _ B) at 1.
    change (Z.testbit (word st 58583%Z mod 2^8) (Z.of_nat i) = true <-> (i<length (word st 58583%Z))%nat).
    rewrite Z.mod_pow2_bits_high by lia. split;[discriminate|lia].
Qed.
End RobSpan.
