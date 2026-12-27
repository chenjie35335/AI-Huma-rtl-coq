From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutRobFlags HumaDutStq HumaDutExLoadAgSelect.
From Huma Require Import HumaDutRobDoneTally HumaDutRobDoneGrant HumaDutReclaim.
From Huma Require Import HumaDutPipelineRpPins HumaDutPipelineL1Rank.
Module PipelineRpGate.
Import PipelineRpPins.
Section Facts.
Variables (d:State) (st:State).
Hypothesis H:observed d st.
Lemma free i:(i<4)%nat -> PhysicalGuard.read d st (id (space i)) (available st i).
Proof.
 intro I. destruct (good _ I) as [A [B _]].
 exact (RobGrant.logical_not _ _ H _ _ _ _ _ B (tap_bit _ _ H _ _ _ A)).
Qed.
Lemma total n : (n<4)%nat ->
 Select.good d st 3 (count n) (RobTally.tally (available st) n).
Proof.
 intros N. induction n as [|n IH];[split;[cbn;lia|reflexivity]|].
 destruct (IH ltac:(lia)) as [X A].
 set (a:=RobTally.tally (available st) n) in *.
 set (b:=available st n).
 assert (T:ev d st (unit n)=value 3 (Z.b2z b)).
 { pose proof (free n ltac:(lia)) as R.
   unfold unit,ev,join,op,node. cbn [evalExpr sfbits]. unfold PhysicalGuard.read in R. rewrite R.
   unfold b. destruct (available st n);reflexivity. }
 assert (V:0<=a+Z.b2z b<2^3) by (destruct b;cbn [Z.b2z];pose proof (RobTally.range (available st) n);unfold a;lia).
 split;[exact V|]. apply (compute _ _ H _ _ _ _ _ _ (proj2 (proj2 (good n ltac:(lia))) ltac:(lia))).
 apply Pack.resize_same;[lia|exact V|].
 unfold ev,prefix. cbn [evalExpr]. unfold ev in A,T. rewrite A,T.
 change (Sret (HMapBits (szBAdd (Build_SZ a 3 false)
    (Build_SZ (Z.b2z b) 3 false))) = value 3 (a+Z.b2z b)).
 unfold szBAdd,szBin,szNorm,szNormZ. cbn [zof szof snof]. rewrite Z.max_id.
 rewrite (Z.mod_small _ _ X),(Z.mod_small (Z.b2z b) (2^3) ltac:(destruct b;cbn;lia)). reflexivity.
Qed.

Lemma rank i j:(0<i<4)%nat -> (j<4)%nat ->
 flag st (id (matches i j))=(RobTally.tally (available st) i=?Z.of_nat j).
Proof.
 intros I J. pose proof (proj2 (proj2 (proj2 (pins i j ltac:(lia) J ltac:(lia)))) (proj1 I)) as A.
 apply ReadRoute.bit_value with (d:=d).
 destruct j as [|j].
 - exact (PipelineL1Rank.zero _ _ _ _ _ H A (total i (proj2 I))).
 - refine (ExLoadAgSelect.equal _ _ H (Stq.Pin (id (matches i (S j))) (ReadZero.page (matches i (S j))) (idx (matches i (S j)))) 3 _ _ _ _ A (total i (proj2 I)) _).
   split;[change (0<=Z.of_nat (S j)<8);lia|reflexivity].
Qed.
Lemma granted i j:(i<4)%nat -> (j<4)%nat -> (i=O -> j=O) ->
 flag st (id (grants i j))=true -> available st i=true /\ accept st j.
Proof.
 intros I J E. destruct (pins _ _ I J E) as [P [_ [D _]]].
 pose proof (logical _ _ H _ _ _ _ _ D (free i I) (RobFlags.bit_at _ _ H _ P)) as G.
 rewrite (ReadRoute.bit_value _ _ _ _ G),andb_true_iff.
 unfold accept. rewrite <- Reclaim.extract by lia.
 do 4 (destruct j;[auto|]);lia.
Qed.
End Facts.
End PipelineRpGate.
