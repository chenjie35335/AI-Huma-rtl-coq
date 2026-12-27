From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutPtwNextEdge.
Import PtwEdge.
From Huma Require Import HumaDutPtwNextLevel HumaDutPtwNextReg.
From Huma Require Import HumaDutPtwNextVpn.
From Huma Require Import HumaDutPtwNextAddress.
Import PtwAddress.
From Huma Require Import HumaDutPtwNextHit.
Import PtwHit.
From Huma Require Import HumaDutPtwNextState.
Import PtwState.
From Huma Require Import HumaDutPtwNextFsm HumaDutPtwNextRoute.
Import PtwFsm PtwRoute PtwVpn.
From Huma Require Import HumaDutPtwNextPacket.
Import PtwPacket.
From Huma Require Import HumaDutPtwNextClient.
Import PtwClient.
From Huma Require Import HumaDutPtwNextSave HumaDutReadTree.
Import PtwSave.
From Huma Require Import HumaDutPtwNextPublish HumaDutPtwNextHistory HumaDutPtwNextPair.
Import PtwPublish PtwHistory PtwPair.
From Huma Require Import HumaDutPtwNextResponse.
Import PtwResponse.
From Huma Require Import HumaDutPtwNextInputs.
Import PtwInputs.
Module PtwGate.
Record route := PathBits {
  x:link; nr:link; wr:link; nw:link; ok:link; hi:link; base:link;
  leaf:link; table:link; ptr:link; reserved:link; ask:link
}.
Definition rd_d := PathBits (L 104268 105 101) (L 212809 109 816) (L 212815 115 4)
  (L 212820 119 174) (L 212831 122 150) (L 212842 115 5) (L 212850 124 264)
  (L 212869 109 818) (L 212897 115 6) (L 212906 129 791) (L 212926 119 175) (L 212934 131 54).
Definition rd_i := PathBits (L 104445 105 107) (L 208755 109 830) (L 208756 115 17)
  (L 208757 119 181) (L 208763 122 154) (L 208779 115 18) (L 208781 124 268)
  (L 208790 109 832) (L 208807 115 19) (L 208816 129 797) (L 208827 119 182) (L 208830 131 55).
Definition line (b:bool) := if b then rd_i else rd_d.
Definition field q i := tap_expr 1 (ReadZero.t (x q) 32 i).
Definition inv a := VExprUniOp VUniNeg (RV.resize 1 a).
Definition and2 a b : RV.expr := VExprBinOp VBinBAnd a b.
Definition or2 a b : RV.expr := VExprBinOp VBinBOr a b.
Definition valid q :=
  atwidth (x q) 32 /\ atwidth (hi q) 1 /\ atwidth (reserved q) 1 /\
  drives (nr q) 1 (inv (field q 1)) /\
  drives (wr q) 1 (and2 (field q 2) (op (nr q))) /\
  drives (nw q) 1 (inv (op (wr q))) /\
  drives (ok q) 1 (and2 (field q 0) (op (nw q))) /\
  drives (base q) 1 (and2 (op (ok q)) (op (hi q))) /\
  drives (leaf q) 1 (or2 (field q 1) (field q 3)) /\
  drives (table q) 1 (inv (op (leaf q))) /\
  drives (ptr q) 1 (and2 (op (base q)) (op (table q))) /\
  drives (ask q) 1 (and2 (op (ptr q)) (op (reserved q))).
Lemma valid_b b : valid (line b).
Proof. destruct b;vm_compute;repeat split. Qed.
Section Gates.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation E a b := (ev d st a = value 1 (Z.b2z b)).
Local Notation B k b := (PhysicalGuard.read d st (id k) b).
Lemma field_bit q i : atwidth (x q) 32 -> 0<=i<32 ->
  E (field q i) (Z.testbit (word st (id (x q))) i).
Proof.
  intros W I. unfold field. rewrite (RobFlags.bit_at d st H).
  - change (value 1 (Z.b2z (bitSlice (word st (id (x q))) i (i+1) =? 1)) =
      value 1 (Z.b2z (Z.testbit (word st (id (x q))) i))).
    rewrite Reclaim.extract by lia. reflexivity.
  - split;[exact W|cbn;lia].
Qed.
Lemma gate k e b : drives k 1 (inv e) -> E e b -> B k (negb b).
Proof.
  intros T V. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,inv,RV.resize,RV.cast in *. cbn [evalExpr]. rewrite V. destruct b;reflexivity.
Qed.
Lemma both k e f a b : drives k 1 (and2 e f) -> E e a -> E f b -> B k (a && b).
Proof.
  intros T V W. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,and2,RV.resize,RV.cast in *. cbn [evalExpr]. rewrite V,W. destruct a,b;reflexivity.
Qed.
Lemma either k e f a b : drives k 1 (or2 e f) -> E e a -> E f b -> B k (a || b).
Proof.
  intros T V W. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,or2,RV.resize,RV.cast in *. cbn [evalExpr]. rewrite V,W. destruct a,b;reflexivity.
Qed.
Lemma implication q : valid q ->
  flag st (id (ask q))=true -> HumaWalkChecker.dut_descend (word st (id (x q)))=true.
Proof.
  intros (X & Y & Z0 & A & C & D & F & G & I & J & K & L) T.
  pose proof (field_bit q 0 X ltac:(lia)) as V.
  pose proof (field_bit q 1 X ltac:(lia)) as R.
  pose proof (field_bit q 2 X ltac:(lia)) as W.
  pose proof (field_bit q 3 X ltac:(lia)) as Exec.
  pose proof (gate _ _ _ A R) as N.
  pose proof (gate _ _ _ D (both _ _ _ _ _ C W N)) as M.
  pose proof (both _ _ _ _ _ G (both _ _ _ _ _ F V M) (tap_bit _ _ H _ _ _ Y)) as O.
  pose proof (gate _ _ _ J (either _ _ _ _ _ I R Exec)) as P.
  pose proof (ReadRoute.bit_value _ _ _ _ (both _ _ _ _ _ L (both _ _ _ _ _ K O P)
    (tap_bit _ _ H _ _ _ Z0))) as E0.
  rewrite E0 in T. rewrite !andb_true_iff in T.
  destruct T as [[[[V0 W0] _] U] _]. unfold HumaWalkChecker.dut_descend. rewrite V0.
  destruct (Z.testbit (word st (id (x q))) 1), (Z.testbit (word st (id (x q))) 2),
    (Z.testbit (word st (id (x q))) 3);try discriminate;reflexivity.
Qed.
Lemma descent (b:bool) :
  flag st (if b then 208830 else 212934)=true -> HumaWalkChecker.dut_descend (root_word st b)=true.
Proof. destruct b;[exact (implication _ (valid_b true))|exact (implication _ (valid_b false))]. Qed.
End Gates.
End PtwGate.
