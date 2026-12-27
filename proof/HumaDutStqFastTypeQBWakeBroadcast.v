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

From Huma Require Import HumaDutWbRobMask.

From Huma Require Import HumaDutGprPositiveMask.

From Huma Require Import HumaDutStqFastTypeQBDMask HumaDutGprPermitPins HumaDutLoadCore
 HumaDutReadRoute.
Import LoadLogic ReadZero.
From Huma Require Import HumaDutBus HumaDutGuard.
Import Bus.
From Huma Require Import HumaDutStore.
Import NativeStore.

From Huma Require Import HumaDutSelect.
Module StqFastTypeQBWakeBroadcast.
Import Select StqFastTypeQBDMask.
Record port:=Port { live:link; tag:tap }.
Definition routes:=[Port (L 52080 246 237) (Tap 52116 7 None 296 612);
Port (L 52169 246 239) (Tap 52206 7 None 296 613);
Port (L 52270 246 241) (Tap 52307 7 None 296 614);
Port (L 52688 246 243) (Tap 52725 7 None 296 615);
Port (L 244928 855 77) (Tap 244927 39 (Some 32) 855 76);
Port (L 244930 855 79) (Tap 244929 39 (Some 32) 855 78);
Port (L 7354 21 78) (Tap 244921 7 None 855 70);
Port (L 7376 21 80) (Tap 244925 7 None 855 74);
Port (L 7249 507 209) (Tap 16304 165 (Some 158) 395 28);
Port (L 7257 507 244) (Tap 16463 165 (Some 158) 418 14);
Port (L 7264 507 280) (Tap 16623 165 (Some 158) 439 474);
Port (L 7272 507 315) (Tap 16780 165 (Some 158) 454 354);
Port (L 7278 507 349) (Tap 16937 165 (Some 158) 470 689);
Port (L 7285 508 17) (Tap 17093 165 (Some 158) 483 890);
Port (L 94384 296 404) (Tap 95730 185 (Some 138) 104 993);
Port (L 94399 296 405) (Tap 95749 185 (Some 138) 104 994);
Port (L 94414 296 406) (Tap 95766 185 (Some 138) 104 995);
Port (L 94431 296 407) (Tap 95785 185 (Some 138) 104 996)].
Definition lane i:=nth i routes (Port (L 0 0 0) (Tap 0 0 None 0 0)).
Lemma shaped i : (i<18)%nat -> atwidth (live (lane i)) 1 /\ proper 7 (tag (lane i)).
Proof. intro I. do 18 (destruct i;[vm_compute;repeat split;auto;try discriminate|]);lia. Qed.
Definition event st v:=exists i,(i<18)%nat /\ flag st (id (live (lane i)))=true /\ pick st 7 (tag (lane i))=v.
Definition meet (mode:bool) (x y:RV.expr):=VExprBinOp (if mode then VBinBAnd else VBinLAnd) x y.
Definition plus (mode:bool) (x y:RV.expr):=VExprBinOp (if mode then VBinBOr else VBinLOr) x y.
Inductive tree:=Match (k c:link) (i:nat) | Disabled (k c:link) | Sum (k:link) (l r:tree).
Definition root x:=match x with Match k _ _ | Disabled k _ | Sum k _ _=>k end.
Fixpoint verify f mode a x:=match x with
 | Match k c i=>Nat.ltb i 18 && drives_b f c 1 (VExprBinOp VBinEq (tap_expr 7 (tag (lane i))) a) &&
   drives_b f k 1 (meet mode (op (live (lane i))) (op c))
 | Disabled k c=>GprPermitFast.shape_b f c 1 && drives_b f k 1 (meet mode (RV.lit 1 0) (op c))
 | Sum k l r=>drives_b f k 1 (plus mode (op (root l)) (op (root r))) &&
    verify f mode a l && verify f mode a r
 end.
Section Eval.
Context {d st} (H:observed d st).
Lemma masked mode k x y b z : drives k 1 (meet mode x y) ->
 ev d st x=value 1 (Z.b2z b) -> ev d st y=value 1 (Z.b2z z) ->
 PhysicalGuard.read d st (id k) (b&&z).
Proof.
 intros W X Y. apply (compute _ _ H _ _ _ _ _ _ W).
 destruct mode;unfold meet,ev,RV.resize,RV.cast in *;cbn [evalExpr sfbits];rewrite X,Y;destruct b,z;reflexivity.
Qed.
Lemma merged mode k x y b z : drives k 1 (plus mode x y) ->
 ev d st x=value 1 (Z.b2z b) -> ev d st y=value 1 (Z.b2z z) ->
 PhysicalGuard.read d st (id k) (b||z).
Proof.
 intros W X Y. apply (compute _ _ H _ _ _ _ _ _ W).
 destruct mode;unfold plus,ev,RV.resize,RV.cast in *;cbn [evalExpr sfbits];rewrite X,Y;destruct b,z;reflexivity.
Qed.
Lemma equal k x y n a : drives k 1 (VExprBinOp VBinEq x y) ->
 good d st 7 x n -> good d st 7 y a -> PhysicalGuard.read d st (id k) (n=?a).
Proof.
 intros D [V E] [B Y]. apply (compute _ _ H _ _ _ _ _ _ D).
 unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in E,Y. rewrite E,Y.
 change (value 1 (Z.land ((Z.b2z ((n mod 2^7) =? (a mod 2^7)) mod 2) mod 2) 1)=value 1 (Z.b2z (n=?a))).
 rewrite (Z.mod_small _ _ V), (Z.mod_small _ _ B). destruct (_=?_);reflexivity.
Qed.
Lemma checked ps mode a v t :
 good d st 7 a v -> verify (WbRobMask.cache ps) mode a t=true ->
 atwidth (root t) 1 /\ (flag st (id (root t))=true -> event st v).
Proof.
 intro T. induction t as [k c i|k c|k l IH r IR];cbn [verify root];rewrite !andb_true_iff.
 - intros [[I B] K]. apply Nat.ltb_lt in I. destruct (shaped i I) as [D E].
   apply drives_ok in B,K. split;[exact (width_of _ _ _ K)|].
   pose proof (equal _ _ _ _ _ B (good_tap _ _ H 7 _ ltac:(lia) E) T) as C.
   pose proof (masked _ _ _ _ _ _ K (tap_bit _ _ H _ _ _ D) C) as F.
   rewrite (ReadRoute.bit_value _ _ _ _ F),andb_true_iff,Z.eqb_eq. intro X. exists i;auto.
 - intros [I K]. apply drives_ok in K. split;[exact (width_of _ _ _ K)|].
   pose proof (masked _ _ _ _ false _ K eq_refl (tap_bit _ _ H _ _ _ (GprPositiveMask.width _ _ _ I))) as F.
   rewrite (ReadRoute.bit_value _ _ _ _ F). discriminate.
 - intros [[K B] C]. apply drives_ok in K. split;[exact (width_of _ _ _ K)|].
   destruct (IH B) as [U A]. destruct (IR C) as [V D].
   pose proof (merged _ _ _ _ _ _ K (tap_bit _ _ H _ _ _ U) (tap_bit _ _ H _ _ _ V)) as F.
   rewrite (ReadRoute.bit_value _ _ _ _ F),orb_true_iff. intros [L0|R0];auto.
Qed.
End Eval.
End StqFastTypeQBWakeBroadcast.
