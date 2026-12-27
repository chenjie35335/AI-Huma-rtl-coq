From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutSelect HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc.
Import Bus Select ReadZero.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

Import ReadZero.

From Huma Require Import HumaDutRobDoneEnqueue.

From Huma Require Import HumaDutNpcDeepJalIqKeep.
Import NpcDeepJalIqKeep.
From Huma Require Import HumaDutNpcDeepJalIqHeld.
From Huma Require Import HumaDutNpcDeepJalIbFire.

Import NpcDeepJalIbFire.

From Huma Require Import HumaDutNpcDeepJalIbLayout.
Import NpcDeepJalIbLayout.
From Huma Require Import HumaDutNpcDeepJalIbEdge.
Import NpcDeepJalIbEdge.

From Huma Require Import HumaDutRobDoneTally.
From Huma Require Import HumaDutNpcDeepJalIbRank.
Import NpcDeepJalIbRank.
From Huma Require Import HumaDutNpcDeepJalIbCompare.
Import NpcDeepJalIbCompare.

From Huma Require Import HumaDutNpcDeepJalIbAgeMatch.
Import NpcDeepJalIbAgeMatch.
From Huma Require Import HumaDutNpcDeepJalIbAgeReduce.
Import NpcDeepJalIbAgeReduce.
Module NpcDeepJalIbAgePush.
Definition incoming:=[L 107961 357 431;L 107956 357 7;L 107946 355 602;L 107940 355 6;
 L 107932 351 6;L 107926 348 7;L 107920 345 6;L 107914 133 556].
Lemma pins:chain 8 incoming.
Proof. vm_compute;repeat constructor. Qed.
Definition push st:=if flag st 108053 then count st 8 else 0.
Lemma range st:0<=push st<=8.
Proof. pose proof (RobTally.range (on st) 8). unfold push,count. destruct (flag _ _);lia. Qed.
Lemma input_val d st:observed d st -> good d st 4 (node 108099) (push st).
Proof.
 intro H. pose proof (sums _ _ H 8 incoming ltac:(exact (Nat.le_refl 8)) pins) as X.
 change (good d st 4 (node 107961) (count st 8)) in X.
 exact (mux d st H 108099 360 184 4 108053 (node 107961) (RV.lit 4 0) _ _ 0 ltac:(vm_compute;reflexivity)
  ltac:(lia) (tap_bit _ _ H 108053 359 240 ltac:(vm_compute;auto)) X ltac:(split;[lia|reflexivity])).
Qed.
Lemma firing d st j : observed d st -> (j<8)%nat ->
 fire st (Z.of_nat j)=(flag st 108053 && on st j).
Proof.
 intros H J. unfold fire. rewrite (gate _ _ H).
 destruct (flag st 108053);[|rewrite Z.bits_0;reflexivity].
 rewrite assembled by lia. unfold on,flag.
 destruct (NpcDeepJalIqHeld.found (Z.of_nat j) ltac:(lia)) as [W _].
 pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ W))) as R.
 change (0<=word st (lane (Z.of_nat j))<2^1) in R.
 destruct (ReadZero.bool1 _ R) as [[|] ->];reflexivity.
Qed.
Definition address st x:=Z.to_nat ((word st 249999+x) mod 64).
Theorem written d st x:observed d st -> 0<=x<push st ->
 writes st (address st x)=true.
Proof.
 intros H X. unfold push in X. destruct (flag st 108053) eqn:Y;[|lia].
 destruct (RobEnqueue.onto (on st) 8 x X) as (i&I&V&E).
 set (r:=address st x).
 assert (B:(r<64)%nat) by (unfold r,address;pose proof (Z.mod_pos_bound (word st 249999+x) 64 ltac:(lia));lia).
 assert (G:Nat.ltb r 64=true) by (apply Nat.ltb_lt;lia).
 unfold writes. change (flag st (id (enable r))=true).
 replace (enable r) with (valid_pin r) by (unfold valid_pin;now rewrite G).
 apply (proj2 (valid _ _ r H ltac:(lia))). exists i. split;[assumption|].
 unfold live,destination,target,index,count. rewrite (firing _ _ _ H I),Y,V,G,E.
 unfold r,address. rewrite Z2Nat.id by (apply Z.mod_pos_bound;lia). now rewrite Z.eqb_refl.
Qed.
Theorem bypass d st i:observed d st -> (i<8)%nat ->
 flag st (id (bpin i))=true -> Z.of_nat i<push st.
Proof.
 intros H I. pose proof (proj1 (valid _ _ (64+i)%nat H ltac:(lia))) as D.
 unfold valid_pin in D. replace (Nat.ltb (64+i) 64) with false in D by (symmetry;apply Nat.ltb_ge;lia).
 replace (64+i-64)%nat with i in D by lia. intro Y. destruct (D Y) as (j&J&Q).
 unfold live,destination,target in Q. replace (Nat.ltb (64+i) 64) with false in Q by (symmetry;apply Nat.ltb_ge;lia).
 replace (64+i-64)%nat with i in Q by lia. rewrite (firing _ _ _ H J),!andb_true_iff,Z.eqb_eq in Q.
 destruct Q as [[A B] C]. unfold push. rewrite A,<-C. exact (strict _ _ _ J B).
Qed.
End NpcDeepJalIbAgePush.
