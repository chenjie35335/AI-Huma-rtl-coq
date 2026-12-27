From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import Bus LoadLogic ReadZero.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutMatchExtract HumaDutMatchTree HumaDutStqWrite.

From Huma Require Import HumaDutTrapLogic HumaDutReclaim HumaDutReadRoute.

From Huma Require Import HumaDutSpecMap.

Import MatchTree.

From Huma Require Import HumaDutResultCheck.
From Huma Require Import HumaDutCsrPathSnapPins.
From Huma Require Import HumaDutCsrPathSnapSelect.

Module CsrPathIqVersionBits.
Import CsrPathSnapPins CsrPathSnapSelect.
Definition eq6 i j:=VExprBinOp VBinEq (op (SpecMap.dest j)) (RV.lit 6 (Z.of_nat (rowno i))).
Lemma cert:(let f:=ResultCheck.cache [false;false;true;true] in
 forallb (fun i=>forallb (fun j=>eq_test f (cmp i j) 1 (eq6 i j)) (seq 0 8)) (seq 0 32))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma compare i j:(j<8)%nat -> drives (cmp i j) 1 (eq6 i j).
Proof.
 intro J. pose proof cert as A. cbv zeta in A.
 apply forallb_forall with (x:=(i mod 32)%nat) in A;[|apply in_seq;pose proof (Nat.mod_upper_bound i 32 ltac:(lia));lia].
 apply forallb_forall with (x:=j) in A;[|apply in_seq;lia].
 apply wired in A. unfold eq6,cmp,req,rowno in A. now rewrite Nat.mod_mod in A by lia.
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma lookup_bit i j:(i<256)%nat -> (j<lanes i)%nat ->
 Z.testbit (contents st (bundle i)) (Z.of_nat (7-j))=SpecMap.hit st (Z.of_nat (rowno i)) j.
Proof.
 intros I J. pose proof (size _ I) as S0. destruct (layout _ I) as (W&U).
 destruct (CsrPathSnapPins.wires _ I) as (_&_&_&_&_&C&_).
 destruct (C j J) as [D E].
 pose proof (MatchExtract.extract st _ (Z.of_nat (7-j)) 1 _ _ W ltac:(lia) ltac:(lia) ltac:(lia)
   (seek _ _ I J)) as X.
 rewrite <-Reclaim.extract by lia.
 change ((MatchExtract.cut (contents st (bundle i)) (Z.of_nat (7-j)) 1=?1)=SpecMap.hit st (Z.of_nat (rowno i)) j).
 rewrite X. unfold MatchExtract.cut. rewrite StqWrite.cut_zero,Z.mod_small by
   (try lia;exact (proj1 (PhysicalPc.get d st H _ _ _ _ (width_of _ _ _ D)))).
 destruct (SpecMap.ports j ltac:(lia)) as [Q V].
 destruct (PhysicalPc.get _ _ H _ _ _ _ V) as [B A].
 assert (Y:PhysicalGuard.read d st (id (cmp i j)) (word st (id (SpecMap.dest j))=?Z.of_nat (rowno i))).
 { apply (compute _ _ H _ _ _ _ _ _ (compare i j ltac:(lia))).
   unfold eq6,ev,op,rd,node,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite A.
   change (value 1 (Z.land ((Z.b2z (word st (id (SpecMap.dest j)) mod 2^6 =? Z.of_nat (rowno i) mod 2^6) mod 2) mod 2) 1) =
     value 1 (Z.b2z (word st (id (SpecMap.dest j))=?Z.of_nat (rowno i)))).
   rewrite (Z.mod_small _ _ B),(Z.mod_small (Z.of_nat (rowno i)) (2^6) ltac:(unfold rowno;pose proof (Nat.mod_upper_bound i 32 ltac:(lia));lia)). destruct (_=?_);reflexivity. }
 exact (ReadRoute.bit_value _ _ _ _ (TrapLogic.band _ _ H _ _ _ _ _ _ _ D (tap_bit _ _ H _ _ _ Q) Y)).
Qed.
Lemma empty i:(i<256)%nat -> flag st (id (control i))=false ->
 forall j,(j<lanes i)%nat -> SpecMap.hit st (Z.of_nat (rowno i)) j=false.
Proof.
 intros I F j J. rewrite <- (lookup_bit _ _ I J).
 destruct (CsrPathSnapPins.wires _ I) as (_&_&_&_&Any&_).
 destruct (layout _ I) as (W&U).
 set (z:=contents st (bundle i)).
 pose proof (MatchTree.evaluate _ _ _ H W) as G. rewrite U in G. fold z in G.
 pose proof G as [B Q]. change (0<=z<256) in B.
 assert (R:PhysicalGuard.read d st (id (control i)) (negb (z =? 0))).
 { apply (compute _ _ H _ _ _ _ _ _ Any).
   unfold any,ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite Q.
   change (value 1 (Z.land ((Z.b2z (negb (z mod 256 =? 0)) mod 2) mod 2) 1) =
      value 1 (Z.b2z (negb (z =? 0)))).
   rewrite (Z.mod_small _ _ B). destruct (z =? 0);reflexivity. }

 change (flag st (id (control i))=false) in F. rewrite (ReadRoute.bit_value _ _ _ _ R) in F.
 apply negb_false_iff in F. apply Z.eqb_eq in F. rewrite F. apply Z.testbit_0_l.
Qed.
End Circuit.
End CsrPathIqVersionBits.
