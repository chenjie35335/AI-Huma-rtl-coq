From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic ReadZero.
From Huma Require Import HumaDutBus HumaDutWbBase.
Import Bus.
From Huma Require Import HumaDutStore HumaDutPack.
Import NativeStore.

From Huma Require Import HumaDutStqFastTypeQBWakePacked.

From Huma Require Import HumaDutNpcDeepLdIqBusySet HumaDutNpcDeepLdIqBusyClear HumaDutCauseGate HumaDutStqFastTypeQBWakeDemand.
Module NpcDeepLdIqBusyBits.
Import StqFastTypeQBWakePacked CauseMux.
Definition offered st i:=flag st (id (NpcDeepLdIqBusySet.pin i)).
Definition freed st i:=flag st (id (NpcDeepLdIqBusyClear.pin i)).
Definition asleep:=StqFastTypeQBWakeDemand.asleep.
Lemma clip128 x : clip 128 x=x mod 2^128.
Proof.
 unfold clip,sized,szBAnd,szNorm,szNormZ. cbn [szof snof zof].
 rewrite !Z.max_id. cbn [zof szof snof].
 rewrite ?Z.mod_mod,(Z.mod_small (2^128-1) (2^128)) by lia.
 replace (2^128-1) with (Z.ones 128) by reflexivity.
 rewrite Z.land_ones,!Z.mod_mod by lia. reflexivity.
Qed.
Lemma inv x i : 0<=i<128 -> Z.testbit (neg 128 x) i=negb (Z.testbit x i).
Proof.
 intro I. unfold neg. rewrite !clip128.
 replace (2^128-1-x mod 2^128) with (Z.lnot (x mod 2^128)+1*2^128) by (unfold Z.lnot;lia).
 rewrite Z.mod_add by lia. rewrite Z.mod_pow2_bits_low,Z.lnot_spec,Z.mod_pow2_bits_low by lia. reflexivity.
Qed.
Lemma trace_all d st i : observed d st -> 0<=i<128 ->
 Z.testbit (word st 7091) i=(offered st i || (asleep st i && negb (freed st i))).
Proof.
 intros H I.
 assert (A:drives (L 7087 2 205) 128 (VExprBinOp VBinBOr (node 235498) (RV.lit 128 0))) by (vm_compute;reflexivity).
 assert (B:drives (L 7088 551 248) 128 (VExprUniOp VUniNeg (RV.resize 128 (bundle NpcDeepLdIqBusyClear.pin)))) by (vm_compute;reflexivity).
 assert (C:drives (L 7090 565 46) 128 (VExprBinOp VBinBAnd (node 7087) (node 7088))) by (vm_compute;reflexivity).
 assert (D:drives (L 7091 568 506) 128 (VExprBinOp VBinBOr (bundle NpcDeepLdIqBusySet.pin) (node 7090))) by (vm_compute;reflexivity).
 destruct (PhysicalPc.get _ _ H 235498 128 848 857 ltac:(vm_compute;auto)) as [V Y].
 set (u:=word st 235498) in *.
 assert (E:rd d st 7087=value 128 u).
 { apply (compute _ _ H _ _ _ _ _ _ A). apply Pack.resize_same;[lia|exact V|].
   unfold ev,node. cbn [evalExpr]. unfold rd in Y. rewrite Y. fold u.
   change (value 128 (Z.lor (u mod 2^128 mod 2^128) 0)=value 128 u).
   rewrite !Z.mod_mod,(Z.mod_small _ _ V),Z.lor_0_r by lia. reflexivity. }
 destruct (read _ _ NpcDeepLdIqBusyClear.pin 0 7 H ltac:(vm_compute;split;congruence) NpcDeepLdIqBusyClear.width) as [x [P W]].
 destruct (read _ _ NpcDeepLdIqBusySet.pin 0 7 H ltac:(vm_compute;split;congruence) NpcDeepLdIqBusySet.width) as [y [Q T]].
 assert (F:rd d st 7088=value 128 (neg 128 x)).
 { apply (compute _ _ H _ _ _ _ _ _ B). unfold ev,RV.resize,RV.cast,bundle. cbn [evalExpr]. unfold ev in P. rewrite P. reflexivity. }
 assert (G:rd d st 7090=value 128 (mask 128 u (neg 128 x))).
 { apply (compute _ _ H _ _ _ _ _ _ C). unfold ev,RV.resize,RV.cast,node. cbn [evalExpr]. unfold rd in E,F. rewrite E,F. reflexivity. }
 set (r:=mask 128 u (neg 128 x)) in *.
 assert (J:rd d st 7091=value 128 (clip 128 (zof (szBOr (sized 128 y) (sized 128 r))))).
 { apply (compute _ _ H _ _ _ _ _ _ D). unfold ev,RV.resize,RV.cast,node,bundle. cbn [evalExpr]. unfold rd in G. unfold ev in Q. rewrite Q,G. reflexivity. }
 unfold word at 1. rewrite (WbBase.observed_pin _ _ _ _ _ J).
 change (Z.testbit (clip 128 (zof (szBOr (sized 128 y) (sized 128 r)))) i=(offered st i || (asleep st i && negb (freed st i)))). unfold r,mask. rewrite !clip128. unfold sized,szBAnd,szBOr,szNorm,szNormZ. cbn [szof snof zof].
 rewrite !Z.max_id. cbn [zof szof snof].
 repeat first [rewrite Z.mod_pow2_bits_low by lia|rewrite Z.lor_spec|rewrite Z.land_spec]. rewrite inv by lia.
 rewrite (W i ltac:(change (0<=i<128);lia)),(T i ltac:(change (0<=i<128);lia)). reflexivity.
Qed.
Lemma trace d st i : observed d st -> 0<i<128 ->
 Z.testbit (word st 7091) i=(offered st i || (asleep st i && negb (freed st i))).
Proof. intros H I. exact (trace_all _ _ i H ltac:(lia)). Qed.
End NpcDeepLdIqBusyBits.
