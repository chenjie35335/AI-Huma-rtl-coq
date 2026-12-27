From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import Bus LoadLogic ReadZero Pack.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutMatchExtract HumaDutMatchTree HumaDutStqWrite.

From Huma Require Import HumaDutStateNextOnehot HumaDutTrapLogic HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutStateNextPriority.

From Huma Require Import HumaDutStateNextPriority.
Import MatchTree.

From Huma Require Import HumaDutStqFastTypeQBDMux.
From Huma Require Import HumaDutStqFastTypeQBDByPins.
Module StqFastTypeQBDBySelect.
Import StqFastTypeQBDByPins StateNextPriority.
Lemma layout i:(i<8)%nat -> well (bundle i) /\ width_of_tree (bundle i)=8 /\
 id (sum i 7)=id (signal i).
Proof.
 assert (A:(let rs:=MatchExtract.pages [102;103]%nat in forallb (fun i=>MatchExtract.ok rs (bundle i)) (seq 0 8))=true)
  by (vm_compute;reflexivity).
 intro I. split.
 - apply (MatchExtract.checked [102;103]%nat). cbv zeta in A.
   apply forallb_forall with (x:=i) in A;[exact A|apply in_seq;lia].
 - do 8 (destruct i;[split;reflexivity|]);lia.
Qed.
Lemma seek i j:(i<8)%nat -> (j<i)%nat ->
 MatchExtract.seek (bundle i) (Z.of_nat (7-j)) 1=Some (id (hit i j),0).
Proof.
 intros I J. do 8 (destruct i;[repeat first [solve [lia] | destruct j;[reflexivity|]]|]);lia.
Qed.
Fixpoint low tr:=match tr with Zero w=>w | Cat u v=>Z.min (width_of_tree v) (low v) | _=>0 end.
Lemma trailing st tr k:0<=k<low tr -> Z.testbit (contents st tr) k=false.
Proof.
 induction tr as [w t|w|u U v V];cbn [low contents];intro K;[lia|apply Z.testbit_0_l|].
 unfold parts. rewrite Z.lor_spec,Z.shiftl_spec_low,Z.mod_pow2_bits_low,V by lia. reflexivity.
Qed.
Lemma bound i:(i<8)%nat -> low (bundle i)=8-Z.of_nat i.
Proof. do 8 (destruct i;[intro;reflexivity|]);lia. Qed.
Lemma cert : forallb (fun z=>existsb (fun k=>firstbit (Z.of_nat z)=?2^Z.of_nat k) (seq 0 8)) (seq 1 255)=true.
Proof. vm_compute;reflexivity. Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma vector q:(q<8)%nat -> StqFastTypeQBDMux.hit st q=true ->
 let z:=contents st (bundle q) in 0<z<256 /\ word st (id (vec q 0))=firstbit z.
Proof.
 intros Q0 F z. destruct (StqFastTypeQBDByPins.wires _ Q0) as (Inv&Inc&D&Any&_).
 destruct (layout _ Q0) as (W&U&_).
 pose proof (MatchTree.evaluate _ _ _ H W) as G. rewrite U in G. fold z in G.
 pose proof G as [B Q]. change (0<=z<256) in B.
 unfold inv in Inv. unfold inc8 in Inc. unfold choose in D.
  assert (I : ev d st (op (vec q 2)) = value 8 (255-z)).
  { apply (compute _ _ H _ _ _ _ _ _ Inv).
    apply resize_same;[lia|change (0<=255-z<256);lia|].
    pose proof (resize_same d st 8 _ _ ltac:(lia) B Q) as V.
    unfold ev in *. cbn [evalExpr]. now rewrite V. }
  assert (A : ev d st (op (vec q 1)) = value 8 (inc z)).
  { apply (compute _ _ H _ _ _ _ _ _ Inc). unfold ev,RV.resize,RV.cast in *.
    cbn [evalExpr sfbits]. rewrite I.
    change (value 8 (Z.land (((255-z) mod 256 + 1) mod 256 mod 256) 255) = value 8 (inc z)).
    rewrite (Z.mod_small (255-z) 256 ltac:(lia)),Zmod_mod.
    change (value 8 (Z.land (inc z) (Z.ones 8)) = value 8 (inc z)).
    unfold inc. rewrite Z.land_ones by lia. now rewrite Zmod_mod. }
 assert (R:PhysicalGuard.read d st (id (control q)) (negb (z =? 0))).
 { apply (compute _ _ H _ _ _ _ _ _ Any).
   unfold any,ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite Q.
   change (value 1 (Z.land ((Z.b2z (negb (z mod 256 =? 0)) mod 2) mod 2) 1) =
      value 1 (Z.b2z (negb (z =? 0)))).
   rewrite (Z.mod_small _ _ B). destruct (z =? 0);reflexivity. }
 split.
 - change (flag st (id (control q))=true) in F. rewrite (ReadRoute.bit_value _ _ _ _ R) in F.
   apply negb_true_iff in F. apply Z.eqb_neq in F. lia.
 - apply (StateNextOnehot.band _ _ H _ _ _ _ _ D G).
   split;[apply Z.mod_pos_bound;lia|exact A].
Qed.
Lemma select i:(i<8)%nat -> StqFastTypeQBDMux.hit st i=true ->
 exists j,(j<i)%nat /\ word st (id (vec i 0))=2^Z.of_nat (7-j) /\ flag st (id (producer j))=true.
Proof.
 intros I F. destruct (vector _ I F) as [B A].
 set (z:=contents st (bundle i)) in *.
 pose proof (proj1 (forallb_forall _ _) cert (Z.to_nat z) ltac:(apply in_seq;lia)) as V.
 apply existsb_exists in V as (k&K&Y). apply in_seq in K. apply Z.eqb_eq in Y. rewrite Z2Nat.id in Y by lia.
 assert (P:Z.testbit z (Z.of_nat k)=true).
 { pose proof (Z.pow2_bits_true (Z.of_nat k) ltac:(lia)) as X.
   rewrite <-Y in X. unfold firstbit in X. rewrite Z.land_spec in X. exact (proj1 (proj1 (andb_true_iff _ _) X)). }
 assert (J:(7-k<i)%nat).
 { destruct (Nat.lt_ge_cases (7-k) i);[auto|].
   pose proof (trailing st (bundle i) (Z.of_nat k) ltac:(rewrite (bound _ I);lia)) as T. unfold z in P. congruence. }
 set (j:=(7-k)%nat) in *. assert (T:(7-j)%nat=k) by (unfold j;lia).
 exists j. split;[exact J|]. rewrite T. split;[exact (eq_trans A Y)|].
 destruct (layout _ I) as (W&U&_). destruct (StqFastTypeQBDByPins.wires _ I) as (_&_&_&_&C&_).
 destruct (C j J) as [D E].
 pose proof (MatchExtract.extract st _ (Z.of_nat (7-j)) 1 _ _ W ltac:(lia) ltac:(lia) ltac:(lia) (seek _ _ I J)) as X.
 rewrite T in X. fold z in X. rewrite <-Reclaim.extract in P by lia.
 change ((MatchExtract.cut z (Z.of_nat k) 1=?1) = true) in P.
 rewrite X in P. unfold MatchExtract.cut in P. rewrite StqWrite.cut_zero,Z.mod_small in P by
   (try lia;exact (proj1 (PhysicalPc.get d st H _ _ _ _ (width_of _ _ _ D)))).
 assert (Q:atwidth (producer j) 1) by (do 7 (destruct j;[vm_compute;auto|]);lia).
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ D (tap_bit _ _ H _ _ _ Q) (tap_bit _ _ H _ _ _ E)) as R.
 change (flag st (id (hit i j))=true) in P. rewrite (ReadRoute.bit_value _ _ _ _ R) in P.
 exact (proj1 (proj1 (andb_true_iff _ _) P)).
Qed.
End Circuit.
End StqFastTypeQBDBySelect.
