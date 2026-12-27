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
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge.
Import PrfEdge.

From Huma Require Import HumaDutStatusBits.

From Huma Require Import HumaDutExMulCapture HumaDutCapture HumaDutStqWrite.
From Huma Require Import HumaDutStqFastTypeQBHeldSlice HumaDutStqDataReg.

From Huma Require Import HumaDutExMulInsert.

Module StqFastTypeQBHeldMulFf.
Import ExMulCapture ExMulInsert StatusBits.
Lemma sample st after k a b x :
 PrfEdge.timing st after -> bank k a b -> Capture.ff 7 (direct x 7) (ReadZero.t k 158 119) ->
 word after (id x)=field (word st (id a)) 41 7.
Proof.
  intros (d & f & H & _ & R & J & U) (A & B & L & D) X.
  pose proof (good_tap _ _ H 79 _ ltac:(lia) A) as [_ V].
  pose proof (good_tap _ _ H 79 _ ltac:(lia) B) as [_ Q].
  pose proof (join_value d st 79 79 _ _ _ _ ltac:(lia) ltac:(lia) V Q) as T.
  pose proof (masked_value d st H k 158 _ true _ D ltac:(lia)
    (StatusBits.bound _ _ 79 79 ltac:(lia) ltac:(lia)) R T) as K.
  rewrite (proj1 (typed _ _ H _ _ _ _ L)) in K.
  assert (M:word st (id k) = packed (word st (id a)) (word st (id b))).
  { unfold word at 1. rewrite K. reflexivity. }

 pose proof (Capture.capture _ _ _ J U _ _ _ X) as AX.
 change (word after (id x) = field (word st (id k)) 119 7) in AX.
 rewrite AX,M. unfold packed. change field with StqWrite.cut.
 rewrite StqWrite.cut_split by lia. exact (StqDataReg.nested _ 1 79 40 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.
Lemma emit d st p x y :
 observed d st -> valid_slot p -> injected st p ->
 StqFastTypeQBHeldSlice.found (fresh p) 41 7 x ->
 StqFastTypeQBHeldSlice.found (fresh p) 34 7 y ->
 field (word st (id (next p))) 41 7=word st x /\ field (word st (id (next p))) 34 7=word st y.
Proof.
 intros H V I X Y. rewrite (selected _ _ H p V I).
 destruct V as (_&_&[_ [_ [A _]]]&_).
 split.
 - exact (proj2 (proj2 (proj2 (StqFastTypeQBHeldSlice.project _ _ _ _ _ _ H A X)))).
 - exact (proj2 (proj2 (proj2 (StqFastTypeQBHeldSlice.project _ _ _ _ _ _ H A Y)))).
Qed.
End StqFastTypeQBHeldMulFf.
