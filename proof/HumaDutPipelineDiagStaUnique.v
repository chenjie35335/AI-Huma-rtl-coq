From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import Bus ReadZero Pack Select.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutMatchFtqLogic.

From Huma Require Import HumaDutPtwNextOneHot HumaDutMatchFtqLogic.

From Huma Require Import HumaDutStqFastTypeAmoTree HumaDutStqFastTypeAmoIssue HumaDutStqFastTypeQBWidthSelect.
From Huma Require Import HumaDutStqFastTypeQBWidthOneHot HumaDutStqFastTypeQBSingleRead HumaDutMatchFtqEdge.
Module PipelineDiagStaUnique.
Import StqFastTypeQBWidthSelect MatchFtqBus StqFastTypeQBSingleRead.
Section Rows.
Variables d st:State.
Hypothesis H:observed d st.
Lemma picked l i:(l<3)%nat -> (i<64)%nat ->
 StqFastTypeAmoTree.route st (StqFastTypeAmoIssue.ports l) i ->
 Z.testbit (word st (id (issue l))) (Z.of_nat i)=true /\ Z.testbit (word st (id (mask l))) (Z.of_nat i)=true.
Proof.
 intros J I R. pose proof (selected st (sel l) _ i ltac:(apply Nat2Z.is_nonneg) (read_masks _ J) R) as X.
 unfold sel in X. cbn [fst snd] in X. split;[exact X|].
 rewrite (StqFastTypeQBWidthOneHot.data _ _ _ H J),Z.land_spec in X by lia.
 destruct (row_mask _ J) as [P V].
 rewrite (same _ _ _ _ _ (wiring _ _ H _ _ _ _ _ _ V ltac:(lia)
    (clear_bits d st 64 ltac:(lia) (node 26963) (op (mask l)) _ _
     (PhysicalPc.get _ _ H 26963 64 121 197 ltac:(vm_compute;auto)) (PhysicalPc.get _ _ H _ _ _ _ P)))),Z.land_spec in X.
 exact (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ X)))).
Qed.
Lemma notmask l (a:link):atwidth a 64 ->
 drives (mask l) 64 (VExprUniOp VUniNeg (RV.resize 64 (op a))) ->
 word st (id (mask l))=2^64-1-word st (id a).
Proof.
 intros A B. destruct (PhysicalPc.get _ _ H _ _ _ _ A) as [W V].
 exact (same _ _ _ _ _ (wiring _ _ H _ _ _ _ _ _ B ltac:(lia)
 (invert _ _ 64 (RV.resize 64 (op a)) _ (conj W (Pack.resize_same d st 64 (op a) _ ltac:(lia) W V))))).
Qed.
Lemma exclusive l r i:(l<3)%nat -> (r<3)%nat -> (i<64)%nat ->
 StqFastTypeAmoTree.route st (StqFastTypeAmoIssue.ports l) i ->
 StqFastTypeAmoTree.route st (StqFastTypeAmoIssue.ports r) i -> l=r.
Proof.
 intros U V I A B.
 destruct (picked _ _ U I A) as [X Y]. destruct (picked _ _ V I B) as [Z W].
 pose proof (notmask 1%nat (L 26935 145 9) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as P.
 pose proof (notmask 2%nat (L 26952 179 10) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as Q.
 pose proof (same _ _ _ _ _ (wiring _ _ H 26935 64 145 9 (VExprBinOp VBinBOr (RV.lit 64 0) (node 26933)) _
   ltac:(vm_compute;reflexivity) ltac:(lia) (set_bits _ _ 64 ltac:(lia) (RV.lit 64 0) (node 26933) 0 _
   ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H 26933 64 133 38 ltac:(vm_compute;auto))))) as E.
 pose proof (same _ _ _ _ _ (wiring _ _ H 26952 64 179 10 (VExprBinOp VBinBOr (node 26935) (node 26950)) _
   ltac:(vm_compute;reflexivity) ltac:(lia) (set_bits _ _ 64 ltac:(lia) (node 26935) (node 26950) _ _
   (PhysicalPc.get _ _ H 26935 64 145 9 ltac:(vm_compute;auto)) (PhysicalPc.get _ _ H 26950 64 163 205 ltac:(vm_compute;auto))))) as F.
 change (word st (id(mask 1))=2^64-1-word st 26935) in P.
 change (word st (id(mask 2))=2^64-1-word st 26952) in Q.
 rewrite E,Z.lor_0_l in P. rewrite F,E,Z.lor_0_l in Q.
 destruct l as [|[|[|l]]],r as [|[|[|r]]];try lia;
  rewrite ?P,?Q,?MatchFtqEdge.invert_bit,?Z.lor_spec in Y by lia;
  rewrite ?P,?Q,?MatchFtqEdge.invert_bit,?Z.lor_spec in W by lia;
  cbn [issue nth id] in X,Z;rewrite ?X,?Z,?orb_true_r in Y;rewrite ?X,?Z,?orb_true_r in W;discriminate.
Qed.
End Rows.
End PipelineDiagStaUnique.
