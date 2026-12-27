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

From Huma Require Import HumaDutResultCheck HumaDutStqFastTypeQBDMux.
From Huma Require Import HumaDutStqFastTypeQBDByPins.
From Huma Require Import HumaDutStqFastTypeQBDBySelect HumaDutStqFastTypeQBDRat
 HumaDutStqFastTypeQBDLookup HumaDutSpecMap.
Module StqFastTypeQBDByBranch.

Import StqFastTypeQBDByPins StqFastTypeQBDBySelect StqFastTypeQBDRat.
Definition compare i j:=VExprBinOp VBinEq (op (addr i)) (op (SpecMap.dest j)).
Lemma wires_eq i j:(i<8)%nat -> (j<i)%nat -> drives (cmp i j) 1 (compare i j).
Proof.
 assert (A:(let f:=ResultCheck.cache (map (fun p=>Nat.eqb p 14 || Nat.eqb p 15) (seq 0 16)) in
   forallb (fun i=>forallb (fun j=>eq_test f (cmp i j) 1 (compare i j)) (seq 0 i)) (seq 0 8))=true)
   by (vm_compute;reflexivity).
 intros I J. cbv zeta in A. apply forallb_forall with (x:=i) in A;[|apply in_seq;lia].
 apply forallb_forall with (x:=j) in A;[|apply in_seq;lia]. exact (ResultCheck.drives_ok _ _ _ _ A).
Qed.
Definition earlier st i j:=flag st (id (producer j)) &&
 (StqFastTypeQBDLookup.rd st i =? word st (id (SpecMap.dest j))).
Section Circuit.
Variables d st:State.
Hypothesis H : observed d st.
Lemma lookup_bit i j:(i<8)%nat -> (j<i)%nat ->
 Z.testbit (contents st (bundle i)) (Z.of_nat (7-j))=earlier st i j.
Proof.
 intros I J. destruct (layout _ I) as (W&U&_).
 destruct (StqFastTypeQBDByPins.wires _ I) as (_&_&_&_&C&_).
 destruct (C j J) as [D E].
 pose proof (MatchExtract.extract st _ (Z.of_nat (7-j)) 1 _ _ W ltac:(lia) ltac:(lia) ltac:(lia)
   (StqFastTypeQBDBySelect.seek _ _ I J)) as X.
 rewrite <-Reclaim.extract by lia.
 change ((MatchExtract.cut (contents st (bundle i)) (Z.of_nat (7-j)) 1=?1)=earlier st i j).
 rewrite X. unfold MatchExtract.cut. rewrite StqWrite.cut_zero,Z.mod_small by
   (try lia;exact (proj1 (PhysicalPc.get d st H _ _ _ _ (width_of _ _ _ D)))).
 assert (Q:atwidth (producer j) 1) by (do 7 (destruct j;[vm_compute;auto|]);lia).
 destruct (PhysicalPc.get _ _ H _ _ _ _ (proj1 (proj2 (StqFastTypeQBDRat.cert _ I)))) as [B A].
 destruct (PhysicalPc.get _ _ H _ _ _ _ (proj2 (SpecMap.ports j ltac:(lia)))) as [F G].
 assert (Y:PhysicalGuard.read d st (id (cmp i j)) (word st (id (addr i))=?word st (id (SpecMap.dest j)))).
 { apply (compute _ _ H _ _ _ _ _ _ (wires_eq _ _ I J)).
   unfold compare,ev,op,rd,node,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite A,G.
   change (value 1 (Z.land ((Z.b2z (word st (id (addr i)) mod 2^6 =? word st (id (SpecMap.dest j)) mod 2^6) mod 2) mod 2) 1) =
     value 1 (Z.b2z (word st (id (addr i))=?word st (id (SpecMap.dest j))))).
   rewrite (Z.mod_small _ _ B),(Z.mod_small _ _ F). destruct (_=?_);reflexivity. }
 exact (ReadRoute.bit_value _ _ _ _ (TrapLogic.band _ _ H _ _ _ _ _ _ _ D (tap_bit _ _ H _ _ _ Q) Y)).
Qed.
Lemma empty i:(i<8)%nat -> StqFastTypeQBDMux.hit st i=false ->
 forall j,(j<i)%nat -> earlier st i j=false.
Proof.
 intros I F j J. rewrite <- (lookup_bit _ _ I J).
 destruct (StqFastTypeQBDByPins.wires _ I) as (_&_&_&Any&_).
 destruct (layout _ I) as (W&U&_).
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
End StqFastTypeQBDByBranch.
