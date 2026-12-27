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

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutReclaim.

From Huma Require Import HumaDutStqFastTypeQBStdTree HumaDutStqFastTypeQBStdBus.
Import StqFastTypeQBStdTree.
Module B165 := StqFastTypeQBStdBus.
From Huma Require Import HumaDutStqFastTypeQBStdSlots HumaDutMatchDiagTrace.
Module StqFastTypeQBStdExpose.
Import StqFastTypeQBStdSlots.
Local Opaque current compact fresh.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma one b n k : B165.valid b -> 0<=n<B165.width b ->
 whole b n k=true -> data st b n -> word st k=1.
Proof.
 intros V N R M. unfold whole in R. destruct (B165.field b n 1) as [[a|]|] eqn:D;try discriminate.
 destruct (offset a) eqn:O;try discriminate. apply Z.eqb_eq in R.
 pose proof (B165.slice d st b n 1 _ H V ltac:(lia) ltac:(lia) ltac:(lia) D) as Y.
 unfold B165.read,pick,StqWrite.cut in Y. rewrite O,R in Y.
 rewrite <- Y. apply Z.eqb_eq. rewrite Reclaim.extract by lia. exact M.
Qed.
Lemma row_value i : (i<16)%nat -> data st (current i) 127 -> word st (id (cell127 i))=1.
Proof.
 intro I. destruct (row _ I) as [[V B] T]. exact (one _ 127 _ V ltac:(lia) T).
Qed.
Lemma packet i : (i<8)%nat -> data st (compact i) 130 -> Z.testbit (word st (line i)) 1=true.
Proof.
 intros I M. destruct (lane _ I) as [[V B] T]. unfold two in T.
 destruct (B165.field _ _ _) as [[a|]|] eqn:D;try discriminate.
 destruct (offset a) as [o|] eqn:O;try discriminate. apply Z.eqb_eq in T.
 pose proof (B165.slice d st _ 129 2 _ H V ltac:(lia) ltac:(lia) ltac:(lia) D) as Y.
 unfold B165.read,pick,StqWrite.cut in Y. rewrite O,T in Y.
 pose proof (f_equal (fun z=>Z.testbit z 1) Y) as Z.
 cbv beta in Z. rewrite MatchDiagTrace.slice_bits in Z by lia.
 exact (eq_trans (eq_sym Z) M).
Qed.
Lemma new i : (i<4)%nat -> data st (fresh i) 127 -> Z.testbit (word st (source i)) 130=true.
Proof.
 intros I M. destruct (input_port _ I) as [[V B] T]. unfold shifted in T.
 destruct (B165.field _ _ _) as [[a|]|] eqn:D;try discriminate.
 destruct (offset a) as [o|] eqn:O;try discriminate. rewrite andb_true_iff,!Z.eqb_eq in T.
 destruct T as [-> R].
 pose proof (B165.slice d st _ 123 42 _ H V ltac:(lia) ltac:(lia) ltac:(lia) D) as Y.
 unfold B165.read,pick,StqWrite.cut in Y. rewrite O,R in Y.
 pose proof (f_equal (fun z=>Z.testbit z 4) Y) as Z.
 cbv beta in Z. rewrite !MatchDiagTrace.slice_bits in Z by lia.
 exact (eq_trans (eq_sym Z) M).
Qed.
End Logic.
End StqFastTypeQBStdExpose.
