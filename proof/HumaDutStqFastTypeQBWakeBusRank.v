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

From Huma Require Import HumaDutGprPositiveMask.

From Huma Require Import HumaDutStqFastTypeQBDMask HumaDutLoadCore HumaDutReadRoute.
Import LoadLogic ReadZero.
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutStore.
Import NativeStore.

From Huma Require Import HumaDutSelect.

From Huma Require Import HumaDutArb HumaDutRobDoneTally HumaDutPack.
Import ReadZero Bus LoadLogic.

From Huma Require Import HumaNative HumaDutGuard HumaDutStqFastTypeQBWakeWires.
Module StqFastTypeQBWakeBusRank.
Import StqFastTypeQBWakeWires StqFastTypeQBDMask Select.
Definition fired st n:=flag st (id (send n)).
Definition chan i:=nth (17-i) Arb.ports (Arb.Channel 0 (L 0 0 0) (L 0 0 0)).
Lemma channel i : (i<18)%nat -> In (chan i) Arb.ports /\ Arb.address (chan i)=addr i /\ Arb.pos (chan i)=Z.of_nat i.
Proof.
 intro I. split.
 - apply nth_In. change ((17-i)<18)%nat. lia.
 - do 18 (destruct i;[split;reflexivity|]);lia.
Qed.
Lemma circuit i : (i<18)%nat ->
 atwidth (get inputs2 i) 1 /\
 drives (get inputs1 i) 1 (la (pin 256009 i) (pin 255990 i)) /\
 drives (send i) 1 (la (op (get inputs1 i)) (op (get inputs2 i))) /\
 (forall n,(n<18)%nat -> drives (sum i n) 5 (VExprBinOp VBinAdd (prior i n) (more i n))) /\
 (forall j,(j<4)%nat ->
 drives (eqpin j i) 1 (eqtest j i) /\
 drives (gate j i) 1 (la (op (send i)) (op (eqpin j i))) /\
 drives (mask j i) 7 (VExprBinOp VBinBAnd (op (addr i)) (GprPositiveMask.spread7 (op (gate j i)))) /\
 (forall n,i=S n -> drives (joinat j i) 7 (VExprBinOp VBinBOr (op (joinat j n)) (op (mask j i))))).
Proof.
 intro I. pose proof (checked _ I) as T. unfold test in T.
 apply andb_true_iff in T as [T M]. apply andb_true_iff in T as [T S].
 apply andb_true_iff in T as [T F]. apply andb_true_iff in T as [T A].
 split;[exact (GprPositiveMask.width _ _ _ T)|]. split;[exact (drives_ok _ _ _ _ A)|].
 split;[exact (drives_ok _ _ _ _ F)|]. split.
 - intros n N. exact (drives_ok _ _ _ _ (proj1 (forallb_forall _ _) S n ltac:(apply in_seq;lia))).
 - intros j J. pose proof (proj1 (forallb_forall _ _) M j ltac:(apply in_seq;lia)) as B.
   apply andb_true_iff in B as [B R]. apply andb_true_iff in B as [B D]. apply andb_true_iff in B as [B G].
   split;[exact (drives_ok _ _ _ _ B)|]. split;[exact (drives_ok _ _ _ _ G)|].
   split;[exact (drives_ok _ _ _ _ D)|]. intros n ->. exact (drives_ok _ _ _ _ R).
Qed.
Section Facts.
Variables d st:State.
Hypothesis H:observed d st.
Lemma active i : (i<18)%nat -> fired st i=true -> pick st 1 (Arb.wen (chan i))=1.
Proof.
 intros I F. destruct (circuit _ I) as [W [A [B _]]].
 destruct (channel _ I) as [In [_ P]].
 pose proof (proj1 (proj1 (Forall_forall _ _) Arb.checked _ In)) as U.
 unfold Arb.wen in U|-*. rewrite P in U|-*.
 destruct (good_tap _ _ H 1 _ ltac:(lia) U) as [R X].
 assert (Q:proper 1 (Tap 255990 18 (Some (Z.of_nat i)) 862 1258)).
 { split;[vm_compute;auto|cbn [offset size];lia]. }
 destruct (good_tap _ _ H 1 _ ltac:(lia) Q) as [S Y].
 destruct (bool1 _ R) as [x T]. destruct (bool1 _ S) as [y V]. rewrite T in X|-*. rewrite V in Y.
 pose proof (logical _ _ H _ _ _ x y A X Y) as C.
 pose proof (logical _ _ H _ _ _ (x&&y) _ B C (tap_bit _ _ H _ _ _ W)) as D.
 unfold fired in F. rewrite (ReadRoute.bit_value _ _ _ _ D) in F. destruct x;[reflexivity|discriminate].
Qed.
Lemma total i n : (i<18)%nat -> (n<=18)%nat ->
 good d st 5 (prior i n) (RobTally.tally (fired st) (Nat.min n i)).
Proof.
 intros I N. induction n as [|n IH];[split;[cbn;lia|reflexivity]|].
 specialize (IH ltac:(lia)). destruct IH as [X A].
 destruct (circuit _ I) as [_ [_ [_ [D _]]]].
 set (a:=RobTally.tally (fired st) (Nat.min n i)) in *.
 set (b:=if Nat.ltb n i then fired st n else false).
 assert (T:ev d st (more i n)=value 5 (Z.b2z b)).
 { unfold more,b. destruct (Nat.ltb n i);[|reflexivity].
   destruct (circuit n ltac:(lia)) as [_ [_ [F _]]].
   pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ F)) as R.
   unfold ev,join,op,node. cbn [evalExpr sfbits]. unfold PhysicalGuard.read in R. rewrite R.
   unfold fired. destruct (flag _ _);reflexivity. }
 assert (U:RobTally.tally (fired st) (Nat.min (S n) i)=a+Z.b2z b).
 { unfold a,b. destruct (Nat.ltb_spec n i).
   - rewrite !Nat.min_l by lia. reflexivity.
   - rewrite !Nat.min_r by lia. cbn [Z.b2z]. lia. }
 assert (V:0<=a+Z.b2z b<2^5) by (destruct b;cbn [Z.b2z];pose proof (RobTally.range (fired st) (Nat.min n i));unfold a;lia).
 rewrite U. split;[exact V|]. apply (compute _ _ H _ _ _ _ _ _ (D n ltac:(lia))).
 apply Pack.resize_same;[lia|exact V|].
 unfold ev. cbn [evalExpr]. unfold ev in A,T. rewrite A,T.
 change (Sret (HMapBits (szBAdd (Build_SZ a 5 false)
    (Build_SZ (Z.b2z b) 5 false))) = value 5 (a+Z.b2z b)).
 unfold szBAdd,szBin,szNorm,szNormZ. cbn [zof szof snof]. rewrite Z.max_id.
 rewrite (Z.mod_small _ _ X),(Z.mod_small (Z.b2z b) (2^5) ltac:(destruct b;cbn;lia)). reflexivity.
Qed.
Lemma same j i : (i<18)%nat -> (j<4)%nat ->
 PhysicalGuard.read d st (id (eqpin j i)) (RobTally.tally (fired st) i =? Z.of_nat j).
Proof.
 intros I J. destruct (circuit _ I) as [_ [_ [_ [_ M]]]]. destruct (M j J) as [D _].
 destruct (total i 18%nat I ltac:(lia)) as [V E]. rewrite Nat.min_r in V,E by lia.
 change (ev d st (op (sum i 17%nat))=value 5 (RobTally.tally (fired st) i)) in E.
 set (x:=RobTally.tally (fired st) i) in *.
 apply (compute _ _ H _ _ _ _ _ _ D).
 unfold ev,RV.resize,RV.cast. destruct j as [|j];cbn [eqtest evalExpr sfbits];unfold ev in E;rewrite E.
 - change (value 1 (Z.land ((Z.b2z ((x mod 2^5) =? 0) mod 2) mod 2) 1)=value 1 (Z.b2z (x=?0))).
   rewrite (Z.mod_small _ _ V). destruct (x=?0);reflexivity.
 - set (a:=Z.of_nat (S j)).
   change (value 1 (Z.land ((Z.b2z ((x mod 2^5) =? (a mod 2^5)) mod 2) mod 2) 1)=value 1 (Z.b2z (x=?a))).
   rewrite (Z.mod_small _ _ V), (Z.mod_small a (2^5) ltac:(unfold a;lia)). destruct (x=?a);reflexivity.
Qed.
Lemma winner j i : (i<18)%nat -> (j<4)%nat -> flag st (id (gate j i))=true ->
 fired st i=true /\ RobTally.tally (fired st) i=Z.of_nat j.
Proof.
 intros I J. destruct (circuit _ I) as [_ [_ [A [_ M]]]]. destruct (M j J) as [_ [D _]].
 pose proof (logical _ _ H _ _ _ (fired st i) _ D (tap_bit _ _ H _ _ _ (width_of _ _ _ A)) (same j i I J)) as R.
 rewrite (ReadRoute.bit_value _ _ _ _ R),andb_true_iff,Z.eqb_eq. auto.
Qed.
End Facts.
End StqFastTypeQBWakeBusRank.
