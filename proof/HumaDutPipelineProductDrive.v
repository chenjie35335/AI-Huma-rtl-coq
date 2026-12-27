From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge.
Import PrfEdge.

From Huma Require Import HumaDutExMulEnable HumaDutExMulIssue HumaDutExMulDispatch HumaDutStatusBits.
From Huma Require HumaMul.
From Huma Require Import HumaDutExMulTrace HumaDutPipelineProductFront HumaDutExMulDest.
Module PipelineProductDrive.

Import StatusBits.
(* From the issue packet and the two register operands through the
   dispatch register, multiplier, slot insertion and winner mux. *)
Theorem trace0 start env snapshots j c :
  DutTrace.legal start env snapshots (S (S j)) ->
  DutTrace.signal (env j) reset_n_id 1 1 -> DutTrace.signal (env (S j)) reset_n_id 1 1 ->
  let st := fst (snapshots j) in let mid := fst (snapshots (S j)) in let after := fst (snapshots (S (S j))) in
  flag st 52775 = true -> field (word st 16304) 0 5 = 14 ->
  field (word st 16304) 114 3 = HumaMul.code c -> field (word st 16304) 117 1 = 0 ->
  field (word st 16304) 126 1 = 1 ->
  flag after 56672 = true ->
  field (word after 53201) 145 1=1 /\
  word after 53437 = HumaMul.expected c (word st 333944) (word st 332044) /\
  bitSlice (word after 53201) 146 153 = field (word st 16304) 158 7.
Proof.
  intros L R R1 st mid after I U F W Den Done.
  pose proof (DutEdge.previous _ _ _ _ L) as L1.
  pose proof (PrfEdge.running _ _ _ _ L1 R) as T.
  destruct (Frame.at_edge _ _ _ _ L1) as [a J].
  destruct (ExMulEnable.pushed _ _ _ T ExMulEnable.wired0 (conj I U)) as [Fire Valid].
  pose proof T as D. destruct D as (d & b & H & _).
  pose proof (ExMulIssue.issue0 d st H Fire) as Q.
  destruct (ExMulDispatch.dispatch _ _ _ _ _ _ T ExMulDispatch.checked0 Q) as (Tag & X & Y & C & Z).
  cbn [ExMulDispatch.p0 ExMulDispatch.dest ExMulDispatch.src1 ExMulDispatch.src2
       ExMulDispatch.func ExMulDispatch.isword id] in Tag,X,Y,C,Z.
  fold st mid in Tag,X,Y,C,Z. rewrite F in C. rewrite W in Z.
  destruct (Frame.at_edge _ _ _ _ L) as [h B].
  destruct (PipelineProductFront.M0.front _ _ _ _ L R1 ltac:(lia) Done) as [Front Ins].
  split.
  - exact (ExMulDest.dest0 _ _ _ _ _ _ T (PrfEdge.running _ _ _ _ L R1) H J B Fire Den Ins Front Done).
  - assert (V:ExMulTrace.transfer0 mid after) by (split;[exact Done|fold after in Front;rewrite Front;exact Ins]).
    pose proof (ExMulTrace.trace0 _ _ _ _ c L R1 C ltac:(unfold flag;fold mid;rewrite Z;reflexivity) V) as G.
    fold mid after in G. rewrite X,Y,Tag in G. exact G.
Qed.
Theorem trace2 start env snapshots j c :
  DutTrace.legal start env snapshots (S (S j)) ->
  DutTrace.signal (env j) reset_n_id 1 1 -> DutTrace.signal (env (S j)) reset_n_id 1 1 ->
  let st := fst (snapshots j) in let mid := fst (snapshots (S j)) in let after := fst (snapshots (S (S j))) in
  flag st 52847 = true -> field (word st 16623) 0 5 = 14 ->
  field (word st 16623) 114 3 = HumaMul.code c -> field (word st 16623) 117 1 = 0 ->
  field (word st 16623) 126 1 = 1 ->
  flag after 56756 = true ->
  field (word after 53218) 145 1=1 /\
  word after 53444 = HumaMul.expected c (word st 333694) (word st 331898) /\
  bitSlice (word after 53218) 146 153 = field (word st 16623) 158 7.
Proof.
  intros L R R1 st mid after I U F W Den Done.
  pose proof (DutEdge.previous _ _ _ _ L) as L1.
  pose proof (PrfEdge.running _ _ _ _ L1 R) as T.
  destruct (Frame.at_edge _ _ _ _ L1) as [a J].
  destruct (ExMulEnable.pushed _ _ _ T ExMulEnable.wired2 (conj I U)) as [Fire Valid].
  pose proof T as D. destruct D as (d & b & H & _).
  pose proof (ExMulIssue.issue2 d st H Fire) as Q.
  destruct (ExMulDispatch.dispatch _ _ _ _ _ _ T ExMulDispatch.checked2 Q) as (Tag & X & Y & C & Z).
  cbn [ExMulDispatch.p2 ExMulDispatch.dest ExMulDispatch.src1 ExMulDispatch.src2
       ExMulDispatch.func ExMulDispatch.isword id] in Tag,X,Y,C,Z.
  fold st mid in Tag,X,Y,C,Z. rewrite F in C. rewrite W in Z.
  destruct (Frame.at_edge _ _ _ _ L) as [h B].
  destruct (PipelineProductFront.M2.front _ _ _ _ L R1 ltac:(lia) Done) as [Front Ins].
  split.
  - exact (ExMulDest.dest2 _ _ _ _ _ _ T (PrfEdge.running _ _ _ _ L R1) H J B Fire Den Ins Front Done).
  - assert (V:ExMulTrace.transfer2 mid after) by (split;[exact Done|fold after in Front;rewrite Front;exact Ins]).
    pose proof (ExMulTrace.trace2 _ _ _ _ c L R1 C ltac:(unfold flag;fold mid;rewrite Z;reflexivity) V) as G.
    fold mid after in G. rewrite X,Y,Tag in G. exact G.
Qed.
End PipelineProductDrive.
