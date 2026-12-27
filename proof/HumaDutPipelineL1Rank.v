From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutExLoadMux.

From Huma Require Import HumaDutResultCheck HumaDutShiftCheck.
From Huma Require Import HumaDutPipelineL1Slots HumaDutRobFlags HumaDutStq HumaDutExLoadAgSelect HumaDutPc.
Module PipelineL1Rank.
Import PipelineL1Slots.
Definition blank:=L 0 0 0.
Definition active j:=if (j<?4)%nat then t (L 129310 501 150) 4 (Z.of_nat j) else ExLoadMux.direct (nth (j-4)%nat [(L 95852 508 464);(L 95856 518 143);(L 95860 524 538);(L 95864 535 471)] blank) 1.
Definition pos j:=nth j [(L 95846 501 560);(L 95847 502 281);(L 95848 502 848);(L 95849 503 741);(L 95853 510 1151);(L 95857 520 222);(L 95861 526 264)] blank.
Definition cmp i j:=nth j (nth (i-14)%nat [
[(L 95865 0 348);(L 95868 502 282);(L 95870 502 849);(L 95872 503 742);(L 95874 504 493);(L 95876 512 97);(L 95878 521 638);(L 95880 528 128)];
[(L 95884 0 349);(L 95886 502 283);(L 95888 502 850);(L 95890 503 743);(L 95892 504 494);(L 95894 512 98);(L 95897 521 639);(L 95899 528 129)];
[(L 95901 0 350);(L 95903 502 284);(L 95905 502 851);(L 95907 503 744);(L 95909 504 495);(L 95912 512 99);(L 95914 521 640);(L 95916 528 130)];
[(L 95918 0 351);(L 95920 502 285);(L 95922 502 852);(L 95924 503 745);(L 95927 504 496);(L 95930 512 100);(L 95934 521 641);(L 95937 528 131)]] []) blank.

Definition place j:=match j with O=>RV.lit 3 0|S n=>op (pos n) end.
Definition order st j:=match j with O=>0|S n=>word st (id (pos n)) end.
Definition match_at i j:= if (i=?14)%nat then not5 (place j) else
 VExprBinOp VBinEq (place j) (RV.lit 3 (Z.of_nat i-14)).
Definition chosen i j:=nth (7-j)%nat (gs i) blank.
Definition test f i j:=ShiftCheck.properb f 1 (active j) &&
 (match j with O=>true|S n=>ShiftCheck.widthb f (pos n) 3 end)&&
 ShiftCheck.drive f (cmp i j) 1 (match_at i j)&&
 ShiftCheck.drive f (chosen i j) 1 (la (tap_expr 1 (active j)) (op (cmp i j))).
Definition memo:=Eval vm_compute in map (fun n=>existsb (Nat.eqb n)
  (0%nat::seq 501 39)) (seq 0 540).
Lemma verified:let f:=ResultCheck.cache memo in
 forallb (fun i=>forallb (test f i) (seq 0 8)) (seq 14 4)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma zero d st l a x : observed d st -> drives l 1 (not5 a) -> Select.good d st 3 a x ->
 PhysicalGuard.read d st (id l) (x=?0).
Proof.
 intros H T [X A]. apply (compute _ _ H _ _ _ _ _ _ T).
 unfold ev,RV.resize,RV.cast,not5;cbn [evalExpr];unfold ev in A; rewrite A.
 change (value 1 (Z.land ((Z.b2z ((x mod 2^3) =? 0) mod 2) mod 2) 1) = value 1 (Z.b2z (x =? 0))).
 rewrite (Z.mod_small _ _ X). destruct (x =? 0);reflexivity.
Qed.
Lemma slot d st i j:observed d st -> (14<=i<18)%nat -> (j<8)%nat ->
 flag st (id (chosen i j))=true -> pick st 1 (active j)=1 /\ order st j=Z.of_nat i-14.
Proof.
 intros H I J. pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) verified
   i ltac:(apply in_seq;lia)) j ltac:(apply in_seq;lia)) as V.
 unfold test in V. rewrite !andb_true_iff in V. destruct V as [[[A B] C] D].
 pose proof (ShiftCheck.drive_ok _ _ _ _ C) as M.
 assert (G:Select.good d st 3 (place j) (order st j)).
 { destruct j as [|n];[split;[cbn;lia|reflexivity]|].
   exact (PhysicalPc.get _ _ H _ _ _ _ (ShiftCheck.width_ok _ _ _ B)). }
 assert (Q:PhysicalGuard.read d st (id (cmp i j)) (order st j=?Z.of_nat i-14)).
 { unfold match_at in M. destruct (i=?14)%nat eqn:E.
   - apply Nat.eqb_eq in E. subst i. exact (zero _ _ _ _ _ H M G).
   - refine (ExLoadAgSelect.equal _ _ H (Stq.Pin (id (cmp i j)) (ReadZero.page (cmp i j)) (idx (cmp i j))) 3 _ _ _ _ M G _).
     split;[change (0<=Z.of_nat i-14<8);lia|reflexivity]. }
 pose proof (logical _ _ H _ _ _ _ _ (ShiftCheck.drive_ok _ _ _ _ D)
   (RobFlags.bit_at _ _ H _ (ShiftCheck.proper_ok _ _ _ A)) Q) as Y.
 rewrite (ReadRoute.bit_value _ _ _ _ Y),andb_true_iff,!Z.eqb_eq. auto.
Qed.
End PipelineL1Rank.
