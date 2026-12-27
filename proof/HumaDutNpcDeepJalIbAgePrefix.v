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

Import Bus.

From Huma Require Import HumaDutRobDoneTally.

From Huma Require Import HumaDutNpcDeepJalIbAgeCommit.
Import NpcDeepJalIbAgeCommit.

From Huma Require Import HumaDutNpcDeepJalIbAgeLast HumaDutRobDoneSpan HumaDutRobDonePhysical
 HumaDutRobDoneCursor HumaDutRobDoneOccupancy.
Module NpcDeepJalIbAgePrefix.
Definition last st i:=Z.testbit (RobPhysical.entry st (RobPhysical.index st i)) 75.
Definition ends st x:=RobTally.tally (last st) (Z.to_nat x).
Lemma prefix d st:observed d st -> forall j,(j<=8)%nat ->
 RobTally.tally (accepted st) j=RobTally.tally (NpcDeepJalIbAgeLast.lane st) (Nat.min j (RobSpan.count st)).
Proof.
 intros H j. destruct (RobSpan.spec _ _ H) as [B X]. induction j as [|j IH];intro J;[reflexivity|].
 change (RobTally.tally (accepted st) j+Z.b2z (accepted st j)=RobTally.tally (NpcDeepJalIbAgeLast.lane st) (Nat.min (S j) (RobSpan.count st))).
 rewrite (IH ltac:(lia)),(NpcDeepJalIbAgeLast.release d st H j ltac:(lia)).
 specialize (X j). rewrite RobSpan.enabled in X.
 change (Z.testbit (word st 58583) (Z.of_nat j)=true <-> (j<RobSpan.count st)%nat) in X.
 destruct (Z.testbit (word st 58583) (Z.of_nat j)) eqn:Z.
 - rewrite !Nat.min_l by lia. reflexivity.
 - assert (L:(RobSpan.count st<=j)%nat) by (destruct (Nat.lt_ge_cases j (RobSpan.count st));[intuition discriminate|lia]).
   rewrite !Nat.min_r by lia. apply Z.add_0_r.
Qed.
Lemma tally_equal (f g:nat->bool) n:
 (forall i,(i<n)%nat -> f i=g i) -> RobTally.tally f n=RobTally.tally g n.
Proof.
 induction n as [|n IH];intro H;[reflexivity|].
 cbn [RobTally.tally]. rewrite (IH ltac:(intros;apply H;lia)),(H n ltac:(lia)). reflexivity.
Qed.
Lemma released d st:observed d st -> RobCursor.valid st ->
 pop st=ends st (RobOccupancy.used st).
Proof.
 intros H V. destruct (RobSpan.spec _ _ H) as [B X].
 unfold pop,ends,RobOccupancy.used. rewrite (prefix d st H 8 ltac:(lia)),Nat.min_r,Nat2Z.id by lia.
 apply tally_equal. intros i I. unfold last,NpcDeepJalIbAgeLast.lane.
 rewrite (RobPhysical.read d st i H V ltac:(lia)). reflexivity.
Qed.
End NpcDeepJalIbAgePrefix.
