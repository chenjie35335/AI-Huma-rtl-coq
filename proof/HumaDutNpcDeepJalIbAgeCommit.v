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
Import Bus Pack Select ReadZero.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

Import ReadZero.

From Huma Require Import HumaDutReclaim.

From Huma Require Import HumaDutRobDoneTally.

Module NpcDeepJalIbAgeCommit.
Definition bitop i:=tap_expr 1 (Tap 109173 8 (Some (Z.of_nat i)) 298 935).
Definition acc i:=nth i [(L 109114 302 750);(L 109122 306 469);(L 109127 309 222);(L 109133 316 49);
 (L 109139 322 746);(L 109145 325 193);(L 109151 329 475);(L 109157 334 156)] (L 0 0 0).
Definition regop i:=match i with O=>RV.lit 4 0|S n=>op (acc n) end.
Lemma adder i:(i<8)%nat -> drives (acc i) 4 (VExprBinOp VBinAdd (regop i) (join 4 1 (RV.lit 3 0) (bitop i))).
Proof. do 8 (destruct i;[vm_compute;reflexivity|]);lia. Qed.
Definition accepted st j:=Z.testbit (word st 109173) (Z.of_nat j).
Definition pop st:=RobTally.tally (accepted st) 8.
Section Net.
Variables d st:State.
Hypothesis H:observed d st.
Lemma connection i:(i<8)%nat -> ev d st (bitop i)=value 1 (Z.b2z (accepted st i)).
Proof.
 intro I. unfold accepted.
 assert (P:proper 1 (Tap 109173 8 (Some (Z.of_nat i)) 298 935)) by
  (split;[vm_compute;auto|cbn;lia]).
 destruct (good_tap d st H 1 _ ltac:(lia) P) as [R T].
 change (0<=bitSlice (word st 109173) (Z.of_nat i) (Z.of_nat i+1)<2) in R.
 change (ev d st (bitop i)=value 1 (Z.b2z (Z.testbit (word st 109173) (Z.of_nat i)))).
 rewrite <- Reclaim.extract by lia.
 destruct (Z.eq_dec (bitSlice (word st 109173) (Z.of_nat i) (Z.of_nat i+1)) 1) as [A|A].
 - rewrite A. change (ev d st (bitop i)=value 1 (bitSlice (word st 109173) (Z.of_nat i) (Z.of_nat i+1))) in T.
   rewrite A in T. exact T.
 - assert (E:bitSlice (word st 109173) (Z.of_nat i) (Z.of_nat i+1)=0) by lia.
   rewrite E. change (ev d st (bitop i)=value 1 (bitSlice (word st 109173) (Z.of_nat i) (Z.of_nat i+1))) in T.
   rewrite E in T. exact T.
Qed.

Lemma count j:(j<=8)%nat -> good d st 4 (regop j) (RobTally.tally (accepted st) j).
Proof.
 induction j as [|j IH];intro J;[split;[cbn;lia|reflexivity]|].
 destruct (IH ltac:(lia)) as [X A]. pose proof (connection j ltac:(lia)) as B.
 pose proof (join_value d st 3 1 (RV.lit 3 0) _ 0 _ ltac:(lia) ltac:(lia) eq_refl B) as Y.
 assert (V:ev d st (join 4 1 (RV.lit 3 0) (bitop j))=value 4 (Z.b2z (accepted st j))).
 { destruct (accepted st j);exact Y. }
 assert (P:0<=RobTally.tally (accepted st) (S j)<2^4) by (pose proof (RobTally.range (accepted st) (S j));lia).
 split;[exact P|]. apply (Frame.compute _ _ H _ _ _ _ _ _ (adder j ltac:(lia))). apply Pack.resize_same;[lia|exact P|].
 unfold ev. cbn [evalExpr]. unfold ev in A,V. rewrite A,V.
 change (Sret (HMapBits (szBAdd (Build_SZ (RobTally.tally (accepted st) j) 4 false)
    (Build_SZ (Z.b2z (accepted st j)) 4 false))) = value 4 (RobTally.tally (accepted st) (S j))).
 unfold szBAdd,szBin,szNorm,szNormZ. cbn [zof szof snof]. rewrite Z.max_id.
 rewrite (Z.mod_small _ _ X),(Z.mod_small (Z.b2z (accepted st j)) (2^4) ltac:(destruct (accepted st j);cbn;lia)). reflexivity.
Qed.
Lemma amount:good d st 4 (node 109157) (pop st).
Proof. exact (count 8 ltac:(lia)). Qed.

End Net.
End NpcDeepJalIbAgeCommit.
