From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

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

From Huma Require Import HumaDutLoadCore.
Import LoadLogic ReadZero.
From Huma Require Import HumaDutBus HumaDutWbBase.
Import Bus.
From Huma Require Import HumaDutStore HumaDutPack.
Import NativeStore.

Module StqFastTypeQBWakePacked.
Fixpoint size_ (h:nat):Z:=match h with O=>1| S k=>2*size_ k end.
Fixpoint expr_ (f:Z->link) (b:Z) (h:nat):RV.expr:=
 match h with
 | O=>op (f b)
 | S k=>let n:=size_ k in join (2*n) n (expr_ f (b+n) k) (expr_ f b k)
 end.
Lemma read d st (f:Z->link) b h :
 observed d st -> 0<size_ h<=128 ->
 (forall i,b<=i<b+size_ h -> atwidth (f i) 1) ->
 exists v,ev d st (expr_ f b h)=value (size_ h) v /\
 forall i,0<=i<size_ h -> Z.testbit v i=flag st (id (f (b+i))).
Proof.
 intros H. revert b. induction h as [|h IH];cbn [size_ expr_];intros b B W.
 - exists (Z.b2z (flag st (id (f b)))). split;[exact (tap_bit _ _ H _ _ _ (W b ltac:(lia)))|].
   intros i I. replace i with 0 by lia. rewrite Z.add_0_r. destruct (flag _ _);reflexivity.
 - destruct (IH b ltac:(lia) ltac:(intros;apply W;lia)) as [l [U A]].
   destruct (IH (b+size_ h) ltac:(lia) ltac:(intros;apply W;lia)) as [r [V C]].
   exists (Pack.both (size_ h) r l). split.
   + exact (Pack.evaluate_join d st (size_ h) _ _ _ _ ltac:(lia) V U).
   + intros i I. destruct (Z_lt_ge_dec i (size_ h)) as [J|J].
     * rewrite Pack.lower by lia. apply A;lia.
     * replace i with (i-size_ h+size_ h) by lia. rewrite Pack.upper,C by lia.
       f_equal. f_equal. f_equal. lia.
Qed.
Definition bundle f:=expr_ f 0 7.
Lemma trace d st f g w :
 observed d st -> drives w 128 (VExprBinOp VBinBOr (bundle f) (bundle g)) ->
 (forall i,0<=i<128 -> atwidth (f i) 1 /\ atwidth (g i) 1) ->
 forall i,0<=i<128 ->
 Z.testbit (word st (id w)) i=(flag st (id (f i)) || flag st (id (g i))).
Proof.
 intros H D W i I.
 destruct (read _ _ f 0 7 H ltac:(vm_compute;split;congruence) (fun j J=>proj1 (W j J))) as [x [U A]].
 destruct (read _ _ g 0 7 H ltac:(vm_compute;split;congruence) (fun j J=>proj2 (W j J))) as [y [V B]].
 set (r:=Z.lor (x mod 2^128) (y mod 2^128)).
 assert (E:rd d st (id w)=value 128 (r mod 2^128)).
 { apply (compute _ _ H _ _ _ _ _ _ D).
   unfold ev,RV.resize,RV.cast,bundle. cbn [evalExpr sfbits].
   unfold ev in U,V. rewrite U,V.
   change (Sret (HMapBits (szBAnd (szCastV (Build_SZ 128 32 false)
      (szBOr (Build_SZ x 128 false) (Build_SZ y 128 false))) (Build_SZ (2^128-1) 128 false)))=value 128 (r mod 2^128)).
   unfold szCastV,szCast',szBAnd,szBOr,szNorm,szNormZ. cbn [szof snof zof].
   rewrite !Z.max_id,!Z.eqb_refl. cbn [zof szof snof].
   rewrite !Z.mod_mod,(Z.mod_small (2^128-1) (2^128)) by lia.
   replace (2^128-1) with (Z.ones 128) by reflexivity.
   rewrite Z.land_ones,!Z.mod_mod by lia. reflexivity. }
 unfold word at 1. rewrite (WbBase.observed_pin _ _ _ _ _ E).
 change (Z.testbit (r mod 2^128) i=(flag st (id (f i)) || flag st (id (g i)))).
 unfold r. rewrite Z.mod_pow2_bits_low,Z.lor_spec,!Z.mod_pow2_bits_low by lia.
 exact (f_equal2 orb (A i I) (B i I)).
Qed.
End StqFastTypeQBWakePacked.
