From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutPc.
Import Bus Select.

From Huma Require Import HumaDutMatchFtqLogic.

Import MatchFtqBus.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutNpcDeepJalIbAgeNext.
Import NpcDeepJalIbAgeNext.

From Huma Require Import HumaDutFrontTail.
From Huma Require Import HumaDutNpcDeepJalIbAgeCapacity.
Import NpcDeepJalIbAgeCapacity.

From Huma Require Import HumaDutNpcDeepJalIbAgeCommit.
Import NpcDeepJalIbAgeCommit.
Module NpcDeepJalIbAgeSpace.
Definition ftqcount st:=word st 255824.
Definition discard st:=(ftq st-(word st 236993+1) mod 64) mod 64.
Definition after st:=(ftqcount st+alloc st-pop st) mod 128.
Definition recover st:=(ftqcount st-discard st) mod 128.
Lemma advance d st : observed d st ->
 good d st 7 (node 128565) ((ftqcount st+Z.b2z (MatchFtqBus.enabled st)) mod 128).
Proof.
 intro H. destruct (PhysicalPc.get _ _ H 255824 7 862 1092 ltac:(vm_compute;auto)) as [X A].
 pose proof (tap_bit _ _ H 108082 360 183 ltac:(vm_compute;auto)) as B.
 assert (V:ev d st (join 7 1 (RV.lit 6 0) (node 108082))=value 7 (Z.b2z (MatchFtqBus.enabled st))).
 { unfold ev,join,RV.cast,node. cbn [evalExpr sfbits]. unfold PhysicalGuard.read in B.
   rewrite B. unfold MatchFtqBus.enabled. destruct (flag st 108082);reflexivity. }
 split;[apply Z.mod_pos_bound;lia|].
 apply (Frame.compute _ _ H 128565 7 361 595 (VExprBinOp VBinAdd (node 255824) (join 7 1 (RV.lit 6 0) (node 108082))) _ ltac:(vm_compute;reflexivity)).
 change (ev d st (node 255824)=value 7 (word st 255824)) in A.
 unfold ev,RV.resize,RV.cast in *. cbn [evalExpr] in *. rewrite A,V.
 set (y:=Z.b2z (MatchFtqBus.enabled st)).
 change (value 7 (Z.land (((word st 255824 mod 2^7 + y mod 2^7) mod 2^7) mod 2^7) (Z.ones 7))=value 7 ((word st 255824 + y) mod 2^7)).
 assert (Y:0<=y<2^7) by (unfold y;destruct (MatchFtqBus.enabled st);cbn;lia).
 rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y) by lia. reflexivity.
Qed.

Lemma regular d st:observed d st -> good d st 7 (node 128573) (after st).
Proof.
 intro H. pose proof (NpcDeepJalIbAgeNext.sum d st H 7 128573 375 35 _ _ _ _ false
  ltac:(auto) ltac:(vm_compute;reflexivity) (advance d st H) (amount d st H)) as R.
 cbn iota in R. rewrite Zminus_mod_idemp_l in R by lia. exact R.
Qed.
Lemma difference d st:observed d st -> good d st 6 (node 128548) (discard st).
Proof.
 intro H. destruct (PhysicalPc.get _ _ H 255825 6 862 1093 ltac:(vm_compute;auto)) as [X A].
 destruct (FrontTail.recovery d st H) as [Y B]. split;[apply Z.mod_pos_bound;lia|].
 apply (Frame.compute _ _ H 128548 6 57 89 (VExprBinOp VBinSub (node 255825) (node 128539)) _ ltac:(vm_compute;reflexivity)).
 change (ev d st (node 255825)=value 6 (word st 255825)) in A.
 unfold ev,RV.resize,RV.cast in *. cbn [evalExpr] in *. rewrite A,B.
 set (y:=(word st 236993+1) mod 64) in *.
 change (value 6 (Z.land (((word st 255825 mod 2^6 - y mod 2^6) mod 2^6) mod 2^6) (Z.ones 6))=value 6 ((word st 255825 - y) mod 2^6)).
 rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y) by lia. reflexivity.
Qed.
Lemma recovery d st:observed d st -> good d st 7 (node 128581) (recover st).
Proof.
 intro H. destruct (PhysicalPc.get _ _ H 255824 7 862 1092 ltac:(vm_compute;auto)) as [X A].
 destruct (difference d st H) as [Y B]. split;[apply Z.mod_pos_bound;lia|].
 assert (V:ev d st (join 7 6 (RV.lit 1 0) (node 128548))=value 7 (discard st)).
 { pose proof (join_value d st 1 6 (RV.lit 1 0) _ 0 _ ltac:(lia) ltac:(lia) eq_refl B) as P.
   unfold parts in P. rewrite (Z.mod_small _ _ Y) in P. exact P. }
 apply (Frame.compute _ _ H 128581 7 96 9 (VExprBinOp VBinSub (node 255824) (join 7 6 (RV.lit 1 0) (node 128548))) _ ltac:(vm_compute;reflexivity)).
 change (ev d st (node 255824)=value 7 (word st 255824)) in A.
 unfold ev,RV.resize,RV.cast in *. cbn [evalExpr] in *. rewrite A,V.
 set (y:=discard st).
 change (value 7 (Z.land (((word st 255824 mod 2^7 - y mod 2^7) mod 2^7) mod 2^7) (Z.ones 7))=value 7 ((word st 255824 - y) mod 2^7)).
 rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ X),(Z.mod_small y) by lia. reflexivity.
Qed.
End NpcDeepJalIbAgeSpace.
