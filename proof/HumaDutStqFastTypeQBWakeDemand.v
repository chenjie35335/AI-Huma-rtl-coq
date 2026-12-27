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

From Huma Require Import HumaDutStqFastTypeQBDReady.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic ReadZero StqFastTypeQBDReady.
From Huma Require Import HumaDutBus HumaDutTrace HumaDutEdge HumaDutWbBase.
Import Bus.
From Huma Require Import HumaDutStore HumaDutPack.
Import NativeStore.
From Huma Require Import HumaDutStqFastTypeQBDTag HumaDutStqWrite.

From Huma Require Import HumaDutStqFastTypeQBWakeLatch HumaDutStqFastTypeQBWakeFlow
 HumaDutStqFastTypeQBWakeCompact HumaDutStqFastTypeQIssue HumaDutStqFastTypeQOrigin.
Module StqFastTypeQBWakeDemand.
Record port:=R { result:link; src2:link; any_:link; core:link; asked:link; inv:link; pulse:link; key_:link; raw:option link }.
Definition lanes:=[R (L 222696 570 600) (L 235528 848 887) (L 222694 568 483) (L 222693 565 1) (L 222691 17 216) (L 222692 551 203) (L 220770 541 109) (L 235531 848 890) None;
R (L 222719 570 603) (L 235563 848 922) (L 222718 568 486) (L 222717 565 7) (L 222715 17 219) (L 222716 551 209) (L 221025 541 112) (L 235566 848 925) (Some (L 222706 107 166));
R (L 222753 570 606) (L 235598 848 957) (L 222752 568 489) (L 222751 565 13) (L 222749 17 222) (L 222750 551 215) (L 221279 541 115) (L 235601 848 960) (Some (L 222739 114 8));
R (L 222796 570 609) (L 235633 848 992) (L 222795 568 492) (L 222793 565 19) (L 222791 17 225) (L 222792 551 221) (L 221532 541 118) (L 235636 848 995) (Some (L 222781 117 624));
R (L 222850 570 612) (L 235668 848 1027) (L 222849 568 495) (L 222848 565 25) (L 222846 17 228) (L 222847 551 227) (L 221787 541 121) (L 235671 848 1030) (Some (L 222836 120 360));
R (L 222915 570 615) (L 235703 848 1062) (L 222913 568 498) (L 222912 565 31) (L 222910 17 231) (L 222911 551 233) (L 222042 541 124) (L 235706 848 1065) (Some (L 222899 123 652));
R (L 222988 570 618) (L 235738 848 1097) (L 222987 568 501) (L 222986 565 37) (L 222983 17 234) (L 222985 551 239) (L 222297 541 127) (L 235741 848 1100) (Some (L 222973 129 106));
R (L 223071 570 621) (L 235773 848 1132) (L 223070 568 504) (L 223069 565 43) (L 223067 17 237) (L 223068 551 245) (L 222552 541 130) (L 235776 848 1135) (Some (L 223057 130 540))].
Definition entry i:=nth i lanes (R z z z z z z z z None).
Definition old st x:=match raw x with Some l=>flag st (id l) | None=>false end.
Definition line_ (x:port):=match raw x with Some l=>op l | None=>RV.lit 1 0 end.
Definition sample a:=VExprBinOp VBinShr (node 223078) (VExprBinOp VBinMul (op a) (RV.num 1)).
Lemma pins i : (i<8)%nat -> let x:=entry i in
 id (result x)=StqFastTypeQBWakeCompact.busy i /\ id (src2 x)=StqFastTypeQBWakeFlow.ren StqFastTypeQBWakeFlow.Src i /\
 id (key_ x)=StqFastTypeQBDTag.operand i /\
 atwidth (src2 x) 1 /\ atwidth (pulse x) 1 /\ atwidth (key_ x) 7 /\
 (match raw x with Some l=>atwidth l 1 | None=>True end) /\
 drives (asked x) 1 (sample (key_ x)) /\
 drives (inv x) 1 (VExprUniOp VUniNot (op (pulse x))) /\
 drives (core x) 1 (la (op (asked x)) (op (inv x))) /\
 drives (any_ x) 1 (VExprBinOp VBinLOr (op (core x)) (line_ x)) /\
 drives (result x) 1 (la (op (src2 x)) (op (any_ x))).
Proof. intro I. do 8 (destruct i;[vm_compute;repeat split|]);lia. Qed.
Lemma used init env s j i :
 DutTrace.legal init env s (S j) -> (i<8)%nat -> StqFastTypeQOrigin.kind (fst(s(S j))) i=6 ->
 flag (fst(s(S j))) (id (src2 (entry i)))=true.
Proof.
 intros L I K. rewrite (StqFastTypeQIssue.rename _ _ _ _ _ L I) in K.
 pose proof (StqFastTypeQBWakeLatch.sent _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I K) as Y.
 rewrite <-(StqFastTypeQBWakeFlow.latchR _ _ _ _ _ _ L I) in Y.
 destruct (pins _ I) as [_ [E [_ [A _]]]]. unfold flag. rewrite E.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ A)) as V. rewrite E in V.
 change (StqWrite.cut (word (fst(s(S j))) (StqFastTypeQBWakeFlow.ren StqFastTypeQBWakeFlow.Src i)) 0 1=1) in Y.
 rewrite StqWrite.cut_zero,(Z.mod_small _ _ V) in Y by lia. rewrite Y. reflexivity.
Qed.
Definition asleep st tag:=Z.testbit (word st 235498) tag.
Lemma table d st a u :
 observed d st -> atwidth a 7 -> drives u 1 (sample a) ->
 flag st (id u)=asleep st (word st (id a)).
Proof.
 intros H V W.
 destruct (PhysicalPc.get _ _ H _ _ _ _ V) as [A X].
 destruct (PhysicalPc.get _ _ H 235498 128 848 857 ltac:(vm_compute;auto)) as [B Y].
 assert (D:drives (L 223078 2 206) 128 (VExprBinOp VBinBOr (node 235498) (RV.lit 128 0)))
    by (vm_compute;reflexivity).
 set (n:=word st (id a)). set (u0:=word st 235498) in *.
 assert (E:rd d st 223078=value 128 u0).
 { apply (compute _ _ H _ _ _ _ _ _ D). apply Pack.resize_same;[lia|exact B|].
   unfold ev,node. cbn [evalExpr]. unfold rd in Y. rewrite Y. fold u0.
   change (value 128 (Z.lor (u0 mod 2^128 mod 2^128) 0)=value 128 u0).
   rewrite !Z.mod_mod,(Z.mod_small _ _ B),Z.lor_0_r by lia. reflexivity. }

 assert (R:rd d st (id u) = value 1 ((Z.shiftr u0 n) mod 2^1)).
 { apply (compute _ _ H _ _ _ _ _ _ W).
   unfold ev,RV.resize,RV.cast,sample,op,node. cbn [evalExpr sfbits].
   unfold rd in X,E. rewrite X,E. fold n.
   change (Sret (HMapBits (szBAnd
     (szCastV (Build_SZ 1 32 false)
        (Build_SZ (Z.shiftr (u0 mod 2^128) (((n mod 2^7) * 1) mod 2^32)) 128 false))
     (Build_SZ (2^1-1) 1 false))) = value 1 ((Z.shiftr u0 n) mod 2^1)).
   change (0<=n<2^7) in A. rewrite (Z.mod_small u0 (2^128) B),(Z.mod_small n (2^7) A),Z.mul_1_r,
      (Z.mod_small n (2^32) ltac:(lia)).
   change (Sret (HMapBits (szBAnd (Build_SZ ((Z.shiftr u0 n) mod 2^1) 1 false)
     (Build_SZ (2^1-1) 1 false))) = value 1 ((Z.shiftr u0 n) mod 2^1)).
   rewrite Pack.mask by (try lia;apply Z.mod_pos_bound;lia). reflexivity. }
 unfold flag. unfold word at 1. rewrite (WbBase.observed_pin _ _ _ _ _ R).
 unfold asleep. fold u0 n. change (((Z.shiftr u0 n) mod 2^1 =? 1)=Z.testbit u0 n).
 assert (E1:0<=n) by exact (proj1 A).
 change ((((Z.shiftr u0 n) mod 2)=?1)=Z.testbit u0 n).
 rewrite <-Z.bit0_mod,Z.shiftr_spec,Z.add_0_l by lia. destruct (Z.testbit u0 n);reflexivity.
Qed.
End StqFastTypeQBWakeDemand.
