From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutExMulMask.
From Huma Require Import HumaDutExMulWinner.

From Huma Require Import HumaDutPipelineWakeDivRank HumaDutPipelineWakeDivPick.
From Huma Require Import HumaDutStqFastTypeQBWakeMulPick.
Module PipelineWakeDivSelect.
Import PipelineWakeDivPick ExMulMask.
Definition first st (b:bool) := flag st 7250 && (if b then negb (flag st 7338) && flag st 7361 else flag st 7338).
Definition second st (b:bool) := flag st 7265 &&
 (let p:=flag st 7338 && negb (flag st 7250) in
  if b then negb p && (flag st 7361 && (flag st 7338 || negb (flag st 7250))) else p).
Lemma bits d st b : observed d st ->
 ev d st (x b)=value 1 (Z.b2z (first st b)) /\ ev d st (y b)=value 1 (Z.b2z (second st b)).
Proof.
 intro H. destruct (PipelineWakeDivRank.ranks _ _ H) as [X Y].
 unfold first,second,ev,x,y,gate,node. cbn [evalExpr]. unfold rd in X,Y.
 rewrite X,Y. destruct b,(flag st 7338),(flag st 7361),(flag st 7250),(flag st 7265);split;reflexivity.
Qed.
Definition picked st b:=
 (flag st 7250=true /\ word st (id (mux b))=data st t0) \/
 (flag st 7265=true /\ word st (id (mux b))=data st t2).
Lemma selected d st b : observed d st -> flag st (id (any_ b))=true -> picked st b.
Proof.
 intros H A. destruct (pins b) as (R&S0&T&U&D).
 destruct (bits _ _ b H) as [X Y].
 assert (Z:PhysicalGuard.read d st (id (any_ b)) (first st b || second st b)).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ D). unfold ev,join,RV.resize,RV.cast.
   cbn [evalExpr]. unfold ev in X,Y. rewrite X,Y. destruct (first st b),(second st b);reflexivity. }
 rewrite (ReadRoute.bit_value _ _ _ _ Z) in A.
 pose proof (masked _ _ H 43 _ _ _ _ _ ltac:(lia) (expand43 _ _) R X) as P.
 pose proof (masked _ _ H 43 _ _ _ _ _ ltac:(lia) (expand43 _ _) S0 Y) as Q.
 destruct (first st b) eqn:F,(second st b) eqn:G;[| | |discriminate].
 - exfalso. revert F G. unfold first,second. clear. generalize (flag st 7338),(flag st 7361),(flag st 7250),(flag st 7265). intros [] [] [] [];destruct b;discriminate.
 - left. split;[exact (proj1 (andb_prop _ _ F))|].
   exact (ExMulWinner.read_word _ _ H _ _ _ U (merge _ _ H 43 _ _ _ _ ltac:(lia) T P Q)).
 - right. split;[exact (proj1 (andb_prop _ _ G))|].
   exact (ExMulWinner.read_word _ _ H _ _ _ U (StqFastTypeQBWakeMulPick.reversed _ _ 43 _ _ _ _ H ltac:(lia) T P Q)).
Qed.
End PipelineWakeDivSelect.
