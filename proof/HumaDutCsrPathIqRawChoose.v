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
From Huma Require Import HumaDutStateNextPriority HumaDutMoveTree.
From Huma Require Import HumaDutSpecMap.
From Huma Require Import HumaDutStateNextPriority.
Import MatchTree.

From Huma Require Import HumaDutCsrPathWawPins.
From Huma Require Import HumaDutCsrPathWawSelect HumaDutCsrPathIqRawPins HumaDutSpecMap HumaDutMoveTree.
Module CsrPathIqRawChoose.
Import CsrPathIqRawPins StateNextPriority.
Lemma layout i:(i<8)%nat -> well (bundle i) /\ width_of_tree (bundle i)=8.
Proof.
 assert (A:(let rs:=MatchExtract.pages [102;103]%nat in forallb (fun i=>MatchExtract.ok rs (bundle i)) (seq 0 8))=true)
  by (vm_compute;reflexivity).
 intro I. split.
 - apply (MatchExtract.checked [102;103]%nat). cbv zeta in A.
   apply forallb_forall with (x:=i) in A;[exact A|apply in_seq;lia].
 - do 8 (destruct i;[reflexivity|]);lia.
Qed.
Lemma seek i j:(i<8)%nat -> (j<i)%nat ->
 MatchExtract.seek (bundle i) (Z.of_nat (7-j)) 1=Some (id (hit i j),0).
Proof.
 intros I J. do 8 (destruct i;[repeat first [solve [lia] | destruct j;[reflexivity|]]|]);lia.
Qed.
Lemma bound i:(i<8)%nat -> CsrPathWawSelect.low (bundle i)=8-Z.of_nat i.
Proof. do 8 (destruct i;[intro;reflexivity|]);lia. Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma vector q:(q<8)%nat -> flag st (id (control q))=true ->
 let z:=contents st (bundle q) in 0<z<256.
Proof.
 intros Q0 F z. destruct (wires _ Q0) as (_&_&Any&_).
 destruct (layout _ Q0) as (W&U).
 pose proof (MatchTree.evaluate _ _ _ H W) as G. rewrite U in G. fold z in G.
 pose proof G as [B Q]. change (0<=z<256) in B.
 assert (R:PhysicalGuard.read d st (id (control q)) (negb (z =? 0))).
 { apply (compute _ _ H _ _ _ _ _ _ Any).
   unfold any,ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite Q.
   change (value 1 (Z.land ((Z.b2z (negb (z mod 256 =? 0)) mod 2) mod 2) 1) =
      value 1 (Z.b2z (negb (z =? 0)))).
   rewrite (Z.mod_small _ _ B). destruct (z =? 0);reflexivity. }
 rewrite (ReadRoute.bit_value _ _ _ _ R) in F. apply negb_true_iff in F. apply Z.eqb_neq in F. lia.
Qed.
Lemma select i:(i<8)%nat -> flag st (id (control i))=true ->
 exists j,(j<i)%nat /\ flag st (id (CsrPathWawPins.producer j))=true /\
 word st (id (MoveTree.addr i))=word st (id (SpecMap.dest j)).
Proof.
 intros I F. pose proof (vector _ I F) as B. cbv zeta in B.
 set (z:=contents st (bundle i)) in *.
 pose proof (proj1 (forallb_forall _ _) CsrPathWawSelect.cert (Z.to_nat z) ltac:(apply in_seq;lia)) as V.
 apply existsb_exists in V as (k&K&Y). apply in_seq in K. apply Z.eqb_eq in Y. rewrite Z2Nat.id in Y by lia.
 assert (P:Z.testbit z (Z.of_nat k)=true).
 { pose proof (Z.pow2_bits_true (Z.of_nat k) ltac:(lia)) as X.
   rewrite <-Y in X. unfold firstbit in X. rewrite Z.land_spec in X. exact (proj1 (proj1 (andb_true_iff _ _) X)). }
 assert (J:(7-k<i)%nat).
 { destruct (Nat.lt_ge_cases (7-k) i);[auto|].
   pose proof (CsrPathWawSelect.trailing st (bundle i) (Z.of_nat k) ltac:(rewrite (bound _ I);lia)) as T. unfold z in P. congruence. }
 set (j:=(7-k)%nat) in *. assert (T:(7-j)%nat=k) by (unfold j;lia).
 exists j. split;[exact J|].
 destruct (layout _ I) as (W&U). destruct (wires _ I) as (_&_&_&C).
 destruct (C j J) as [D E].
 pose proof (MatchExtract.extract st _ (Z.of_nat (7-j)) 1 _ _ W ltac:(lia) ltac:(lia) ltac:(lia) (seek _ _ I J)) as X.
 rewrite T in X. fold z in X. rewrite <-Reclaim.extract in P by lia.
 change ((MatchExtract.cut z (Z.of_nat k) 1=?1) = true) in P.
 rewrite X in P. unfold MatchExtract.cut in P. rewrite StqWrite.cut_zero,Z.mod_small in P by
   (try lia;exact (proj1 (PhysicalPc.get d st H _ _ _ _ (width_of _ _ _ D)))).
 assert (Q:atwidth (CsrPathWawPins.producer j) 1) by (do 7 (destruct j;[vm_compute;auto|]);lia).
 assert (A:atwidth (MoveTree.addr i) 6) by (do 8 (destruct i;[vm_compute;auto|]);lia).
 pose proof (proj2 (SpecMap.ports j ltac:(lia))) as V.
 pose proof (PhysicalPc.get d st H _ _ _ _ A) as W1.
 pose proof (PhysicalPc.get d st H _ _ _ _ V) as W2.
 assert (R:PhysicalGuard.read d st (id (cmp i j))
    (word st (id (MoveTree.addr i)) =? word st (id (SpecMap.dest j)))).
 { apply (compute _ _ H _ _ _ _ _ _ E).
   unfold same,op,ev,node,RV.resize,RV.cast. cbn [evalExpr sfbits].
   destruct W1 as [T1 W1]. destruct W2 as [T2 W2]. unfold rd in W1,W2. rewrite W1,W2.
   set (x:=word st (id (MoveTree.addr i))) in *. set (y:=word st (id (SpecMap.dest j))) in *.
   change (value 1 (Z.land ((Z.b2z ((x mod 2^6) =? (y mod 2^6)) mod 2) mod 2) 1) = value 1 (Z.b2z (x=?y))).
   rewrite (Z.mod_small _ _ T1),(Z.mod_small _ _ T2). destruct (x=?y);reflexivity. }
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ D (tap_bit _ _ H _ _ _ Q) R) as Reply.
 change (flag st (id (hit i j))=true) in P. rewrite (ReadRoute.bit_value _ _ _ _ Reply),andb_true_iff,Z.eqb_eq in P.
 exact P.
Qed.
End Circuit.
End CsrPathIqRawChoose.
