From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute HumaDutArbKill HumaDivControl.
From Huma Require Import HumaDutExDiv HumaDiv HumaDutArbBus.
From Huma Require Import HumaDutExDivSign.
From Huma Require Import HumaDutExDivWin HumaDutStqWrite.
Module ExDivBus.
Import ExDiv ExDivSign ExDivWin ArbBus.
Record port := Port { deps:link; lhs:link; rhs:link; packed:link; alt:bus }.
Definition leaf k w := Wire w (direct k w).
Definition main p := Cat (Cat (leaf (result p) 32) (Zero 7))
  (Cat (leaf (dest p) 7) (leaf (we p) 1)).
Definition body c p w :=
 join 193 192 (op (done c)) (join 192 145 (expr (main p))
  (join 145 108 (join 37 5 (op (deps w)) (RV.lit 5 15))
   (join 108 101 (op (rob p)) (RV.lit 101 0)))).
Definition frame st c p w :=
 parts (word st (id (done c))) (parts (val st (main p))
   (parts (parts (word st (id (deps w))) 15 32 5)
          (parts (word st (id (rob p))) 0 7 101) 37 108) 47 145) 1 192.
Definition wired c p w :=
 valid (main p) /\ atwidth (done c) 1 /\ atwidth (deps w) 32 /\ atwidth (rob p) 7 /\
 valid (alt w) /\ width (alt w) = 193 /\
 drives (lhs w) 193 (VExprBinOp VBinBAnd (body c p w) (mask c 0)) /\
 drives (rhs w) 193 (VExprBinOp VBinBAnd (expr (alt w)) (mask c 1)) /\
 drives (packed w) 193 (VExprBinOp VBinBOr (op (lhs w)) (op (rhs w))).
Definition port0 := Port (L 56818 23 746) (L 53208 333 394) (L 53209 377 104) (L 53210 379 185)
   (Cat (Cat (Cat (leaf (L 52804 296 96) 1)
   (leaf (L 54558 365 102) 32))
   (Cat (Zero 7)
   (leaf (L 236735 849 763) 7)))
   (Cat (Cat (Cat (Cat (leaf (L 236734 849 762) 1)
   (leaf (L 52805 23 732) 32))
   (Cat (leaf (L 236749 849 777) 5)
   (leaf (L 236752 849 780) 7)))
   (Cat (Cat (leaf (L 236751 849 779) 1)
   (Zero 34))
   (Cat (leaf (L 236732 849 760) 5)
   (leaf (L 236739 849 767) 6))))
   (Cat (Cat (Cat (leaf (L 236750 849 778) 32)
   (leaf (L 236740 849 768) 1))
   (Cat (leaf (L 236743 849 771) 3)
   (Wire 5 (t (L 236744 849 772) 7 2))))
   (Cat (Cat (leaf (L 236746 849 774) 1)
   (leaf (L 236759 849 787) 6))
   (Cat (leaf (L 236758 849 786) 1)
   (leaf (L 236748 849 776) 6)))))).
Lemma checked0 : wired lane0 path0 port0.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Definition port1 := Port (L 56898 23 749) (L 53224 334 0) (L 53225 377 126) (L 53226 379 187)
   (Cat (Cat (Cat (leaf (L 52877 296 100) 1)
   (leaf (L 55547 365 104) 32))
   (Cat (Zero 7)
   (leaf (L 236851 849 879) 7)))
   (Cat (Cat (Cat (Cat (leaf (L 236850 849 878) 1)
   (leaf (L 52878 23 736) 32))
   (Cat (leaf (L 236865 849 893) 5)
   (leaf (L 236868 849 896) 7)))
   (Cat (Cat (leaf (L 236867 849 895) 1)
   (Zero 34))
   (Cat (leaf (L 236848 849 876) 5)
   (leaf (L 236855 849 883) 6))))
   (Cat (Cat (Cat (leaf (L 236866 849 894) 32)
   (leaf (L 236856 849 884) 1))
   (Cat (leaf (L 236859 849 887) 3)
   (Wire 5 (t (L 236860 849 888) 7 2))))
   (Cat (Cat (leaf (L 236862 849 890) 1)
   (leaf (L 236875 849 903) 6))
   (Cat (leaf (L 236874 849 902) 1)
   (leaf (L 236864 849 892) 6)))))).
Lemma checked1 : wired lane1 path1 port1.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma packed_correct c a p w :
 wired c p w -> priority c a -> sel st (done c)=true ->
 word st (id (packed w)) = frame st c p w.
Proof.
 intros (T & D & B & R & A & W & L & M & O) P S.
 destruct (enabled_mask _ _ H c a P S) as [E F].
 apply (combine _ _ H _ _ _ _ _ _ _ L M O E F).
 - split;[apply range;lia|].
   pose proof (proj2 (PhysicalPc.get _ _ H _ _ _ _ D)) as V.
   pose proof (proj2 (PhysicalPc.get _ _ H _ _ _ _ B)) as X.
   pose proof (proj2 (PhysicalPc.get _ _ H _ _ _ _ R)) as Y.
   pose proof (join_value d st 32 5 (op (deps w)) (RV.lit 5 15) _ 15 ltac:(lia) ltac:(lia) X eq_refl) as Q.
   pose proof (join_value d st 7 101 (op (rob p)) (RV.lit 101 0) _ 0 ltac:(lia) ltac:(lia) Y eq_refl) as U.
   pose proof (join_value d st 37 108 _ _ _ _ ltac:(lia) ltac:(lia) Q U) as Z0.
   pose proof (join_value d st 47 145 _ _ _ _ ltac:(lia) ltac:(lia) (proj2 (evaluate _ _ _ H T)) Z0) as J.
   exact (join_value d st 1 192 (op (done c)) _ _ _ ltac:(lia) ltac:(lia) V J).
 - exists (val st (alt w)). rewrite <- W. exact (proj2 (evaluate _ _ _ H A)).
Qed.
Lemma upper_field c p w i n t :
 wired c p w -> 0<=i -> 0<n -> i+n<=47 -> field (main p) i n = Some (Some t) ->
 StqWrite.cut (frame st c p w) (145+i) n = pick st n t.
Proof.
 intros [T _] I N B F. unfold frame.
 rewrite StqWrite.cut_split by lia. rewrite (proj2 (Z.ltb_lt (145+i) 192) ltac:(lia)).
 rewrite StqWrite.cut_split by lia. rewrite (proj2 (Z.ltb_ge (145+i) 145) ltac:(lia)).
 replace (145+i-145) with i by lia. exact (slice _ _ _ _ _ _ H T I N B F).
Qed.
Definition read_field st w i n := StqWrite.cut (word st (id (packed w))) i n.
Theorem winner_value c a p w :
 wired c p w -> priority c a -> ExDivSign.valid p ->
 sel st (done c)=true -> sel st (is_half p)=false ->
 sel st (any a)=true /\ word st (id (winner c))=1 /\
 read_field st w 160 32 = DC.answer (project st c p) /\
 (read_field st w 101 7,read_field st w 146 7,read_field st w 145 1 =? 1) = DC.dest (saved st p) /\
 read_field st w 113 32 = word st (id (deps w)).
Proof.
 intros W P V C Full.
 destruct (selected _ _ H _ _ P C) as [G A]. split;[exact A|]. split;[exact G|].
 unfold read_field. rewrite (packed_correct _ _ _ _ W P C).
 split.
 - rewrite <- (output_value _ _ H c _ V Full).
   exact (upper_field _ _ _ 15 32 (direct (result p) 32) W ltac:(lia) ltac:(lia) ltac:(lia) eq_refl).
 - replace 146 with (145+1) by reflexivity. rewrite (upper_field _ _ _ 1 7 (direct (dest p) 7) W ltac:(lia) ltac:(lia) ltac:(lia) eq_refl).
   replace 145 with (145+0) by reflexivity. rewrite (upper_field _ _ _ 0 1 (direct (we p) 1) W ltac:(lia) ltac:(lia) ltac:(lia) eq_refl).
   destruct W as (T & D & B & R & _). unfold frame.
   assert (robcut:forall x y z, StqWrite.cut (parts x (parts y (parts z
     (parts (word st (id (rob p))) 0 7 101) 37 108) 47 145) 1 192) 101 7 = word st (id (rob p))).
   { intros. do 4 (rewrite StqWrite.cut_split by lia; cbn [Z.ltb Z.compare Pos.compare Pos.compare_cont]).
     rewrite StqWrite.cut_zero by lia. apply Z.mod_small. exact (proj1 (PhysicalPc.get _ _ H _ _ _ _ R)). }
   rewrite robcut. split;[reflexivity|].
   do 4 (rewrite StqWrite.cut_split by lia; cbn [Z.ltb Z.compare Pos.compare Pos.compare_cont]).
   change (StqWrite.cut (word st (id (deps w))) 0 32 = word st (id (deps w))).
   rewrite StqWrite.cut_zero by lia. apply Z.mod_small. exact (proj1 (PhysicalPc.get _ _ H _ _ _ _ B)).
Qed.
End Circuit.
End ExDivBus.
