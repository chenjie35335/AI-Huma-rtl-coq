From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import Bus ReadZero.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutWbRobMask.

From Huma Require Import HumaDutExLoadBits.
Import WbRobMask.
From Huma Require Import HumaDutStqFastTypeQBStdTree HumaDutStqFastTypeQBStdBus.
Import StqFastTypeQBStdTree.
Module B165 := StqFastTypeQBStdBus.
From Huma Require Import HumaDutStqFastTypeQBStdSlots HumaDutStqFastTypeQBStdWrite
 HumaDutStqFastTypeQBStdCause HumaDutMatchDiagTrace.

From Huma Require Import HumaDutStqFastTypeQBStdCompact HumaDutStqFastTypeQBStdIssue.

From Huma Require Import HumaDutStqFastTypeQBDWire.
Module StqFastTypeQBDGate.
Import StqFastTypeQBStdSlots StqFastTypeQBStdCause.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma recover ps w feed bound n v :
 (w=165 \/ w=168) -> 0<=n<w ->
 (forall i, (i<bound)%nat -> B165.valid (feed i) /\ B165.width (feed i)=w) ->
 verify (cache ps) w feed bound v=true ->
 atwidth (root v) w /\
 (hit st v n <-> exists k, (k<bound)%nat /\ route st v k /\ data st (feed k) n).
Proof.
 intros W N V. induction v as [l i g|l a A b B];cbn [verify root route].
 - rewrite !andb_true_iff,Z.ltb_lt. intros [[I G] D].
   apply drive_ok in D. split;[exact (width_of _ _ _ D)|].
   assert (K:(i<bound)%nat) by lia. destruct (V i K) as [X Y].
   pose proof (B165.evaluate _ _ _ H X) as E. rewrite Y in E.
   pose proof (ExLoadBits.conjunction d st w _ _ _ _ (ExLoadBits.from_good d st _ _ _ E)
     (distribution d st H w g W (tap_ok _ _ _ G))) as F.
   pose proof (ExLoadBits.drive d st H l w _ _ ltac:(lia) D F n N) as T.
   unfold hit. cbn [root]. unfold ExLoadBits.test in T. rewrite T,andb_true_iff,Z.eqb_eq.
   split;[|intros [k [_ [[<- R] P]]];exact (conj P R)]. intros [P R]. exists i. exact (conj K (conj (conj eq_refl R) P)).
 - rewrite !andb_true_iff. intros [[I J] D]. apply drive_ok in D.
   split;[exact (width_of _ _ _ D)|]. destruct (A I) as [P U]. destruct (B J) as [Q T].
   pose proof (ExLoadBits.disjunction d st w (op (root a)) (op (root b)) _ _
     (ExLoadBits.from_good d st w (op (root a)) _ (PhysicalPc.get _ _ H _ _ _ _ P))
     (ExLoadBits.from_good d st w (op (root b)) _ (PhysicalPc.get _ _ H _ _ _ _ Q))) as F.
   pose proof (ExLoadBits.drive d st H l w _ _ ltac:(lia) D F n N) as R.
   unfold hit. cbn [root]. unfold ExLoadBits.test in R. rewrite R,orb_true_iff.
   split.
   + intros [L|L];[destruct (proj1 U L) as [i [K [S O]]]|destruct (proj1 T L) as [i [K [S O]]]];
    exists i;auto.
   + intros [i [K [[S|S] O]]];[left;apply (proj2 U)|right;apply (proj2 T)];exists i;auto.
Qed.

Lemma issue i n : (i<3)%nat -> 0<=n<165 ->
 hit st (StqFastTypeQBStdIssue.ports i) n <->
 exists k,(k<16)%nat /\ route st (StqFastTypeQBStdIssue.ports i) k /\ data st (current k) n.
Proof. intros I N. exact (proj2 (recover _ 165 current 16 n _ ltac:(auto) N
  (fun j J=>proj1 (row j J)) (StqFastTypeQBStdIssue.pins i I))). Qed.
Lemma write i n : (i<16)%nat -> 0<=n<165 ->
 hit st (StqFastTypeQBStdWrite.ports i) n <->
 exists k,(k<4)%nat /\ route st (StqFastTypeQBStdWrite.ports i) k /\ data st (fresh k) n.
Proof. intros I N. exact (proj2 (recover _ 165 fresh 4 n _ ltac:(auto) N
  (fun j J=>proj1 (input_port j J)) (StqFastTypeQBStdWrite.pins i I))). Qed.
Lemma compress i n : (i<4)%nat -> 0<=n<168 ->
 hit st (StqFastTypeQBStdCompact.ports i) n <->
 exists k,(k<8)%nat /\ route st (StqFastTypeQBStdCompact.ports i) k /\ data st (compact k) n.
Proof. intros I N. exact (proj2 (recover _ 168 compact 8 n _ ltac:(auto) N
  (fun j J=>proj1 (lane j J)) (StqFastTypeQBStdCompact.pins i I))). Qed.
Lemma sent k n : (k<4)%nat -> 0<=n<123 ->
 data st (fresh k) n <-> hit st (StqFastTypeQBStdCompact.ports k) n.
Proof.
 intros K N. destruct (StqFastTypeQBDWire.whole _ K) as [t [Y [O A]]].
 pose proof (B165.slice d st _ 0 123 _ H (proj1 (proj1 (input_port _ K))) ltac:(lia) ltac:(lia) ltac:(rewrite (proj2 (proj1 (input_port _ K)));lia) Y) as C.
 unfold B165.read,pick,StqWrite.cut in C. rewrite O,A in C.
 pose proof (f_equal (fun z=>Z.testbit z n) C) as Z. cbv beta in Z.
 rewrite !MatchDiagTrace.slice_bits,Z.add_0_r,(proj2 (Z.ltb_ge n 0) ltac:(lia)),(proj2 (Z.leb_gt 123 n) ltac:(lia)) in Z by lia. cbn [orb] in Z. unfold data,hit. rewrite (root_at _ K),Z. reflexivity.
Qed.
Lemma written i n : (i<16)%nat -> 0<=n<123 ->
 hit st (StqFastTypeQBStdWrite.ports i) n <->
 exists k,(k<8)%nat /\ dispatched st i k /\ data st (compact k) n.
Proof.
 intros I N. rewrite (write i n I ltac:(lia)). split.
 - intros (m&M&A&B). rewrite (sent _ _ M N),(compress m n M ltac:(lia)) in B.
   destruct B as (k&K&Y&Z). exists k. split;[exact K|]. split;[exists m;tauto|exact Z].
 - intros (k&K&[m [M [A B]]]&Z). exists m. split;[exact M|]. split;[exact A|].
   rewrite (sent _ _ M N),(compress m n M ltac:(lia)). exists k;tauto.
Qed.
Lemma high k n : (k<4)%nat -> 123<=n<165 ->
 data st (fresh k) n <-> hit st (StqFastTypeQBStdCompact.ports k) (3+n).
Proof.
 intros K N. destruct (StqFastTypeQBDWire.upper _ K) as [t [Y [O A]]].
 pose proof (B165.slice d st _ 123 42 _ H (proj1 (proj1 (input_port _ K))) ltac:(lia) ltac:(lia) ltac:(rewrite (proj2 (proj1 (input_port _ K)));lia) Y) as C.
 unfold B165.read,pick,StqWrite.cut in C. rewrite O,A in C.
 pose proof (f_equal (fun z=>Z.testbit z (n-123)) C) as Z. cbv beta in Z.
 rewrite !MatchDiagTrace.slice_bits,(proj2 (Z.ltb_ge (n-123) 0) ltac:(lia)),(proj2 (Z.leb_gt 42 (n-123)) ltac:(lia)) in Z by lia.
 cbn [orb] in Z. unfold data,hit. rewrite (root_at _ K).
 replace (n-123+123) with n in Z by lia. replace (n-123+126) with (3+n) in Z by lia. rewrite Z;reflexivity.
Qed.
Lemma upper i n : (i<16)%nat -> 123<=n<165 ->
 hit st (StqFastTypeQBStdWrite.ports i) n <->
 exists k,(k<8)%nat /\ dispatched st i k /\ data st (compact k) (3+n).
Proof.
 intros I N. rewrite (write i n I ltac:(lia)). split.
 - intros (m&M&A&B). rewrite (high _ _ M N),(compress m (3+n) M ltac:(lia)) in B.
   destruct B as (k&K&Y&Z). exists k. split;[exact K|]. split;[exists m;tauto|exact Z].
 - intros (k&K&[m [M [A B]]]&Z). exists m. split;[exact M|]. split;[exact A|].
   rewrite (high _ _ M N),(compress m (3+n) M ltac:(lia)). exists k;tauto.
Qed.
End Logic.
End StqFastTypeQBDGate.
