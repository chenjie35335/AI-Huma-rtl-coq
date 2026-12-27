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
Local Open Scope Z_scope.
From Huma Require Import HumaDutExDivZero HumaDutExDivShape.
From Huma Require Import HumaDutResetZero.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
From Huma Require Import HumaDutResetEval HumaDutResetRows HumaDutInitialBoot HumaDutEdge HumaDutExDivTrace HumaDutLoadCore.
From Huma Require Import HumaDutResetPipeRows HumaDutResetPropagate HumaDutInput.
Module ResetPipeMux.
Import Frame NativeStore Bus Unique ResetZero ResetEval ResetPropagate ResetPipeRows.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma read0 k w p n:located p n k w -> word st k=0 -> rd d st k=value w 0.
Proof.
 intros D Z. destruct (typed _ _ H _ _ _ _ D) as [R [x [_ E]]].
 rewrite R,E. unfold word in Z. rewrite E in Z. change (x=0) in Z. now subst x.
Qed.
Lemma invert a b p n w : row_at cells p n=Some (assignment b 1 (VExprUniOp VUniNot (node a))) ->
 rd d st a=value w 0 -> rd d st b=value 1 1.
Proof.
 intros E A. apply (compute _ _ H _ _ _ _ _ _ E). unfold RV.resize,RV.cast,ev,node.
 cbn [evalExpr]. unfold rd in A. rewrite A. reflexivity.
Qed.
Lemma outval k w p n e x : row_at cells p n=Some (assignment k w e) ->
 rd d st k=value w x -> word st k=x.
Proof.
 intros E A. rewrite Frame.read_eq in A by exact (proj1 (Frame.lookup _ _ H _ _ _ E)).
 unfold word. now rewrite A.
Qed.
Lemma invert1 a b p n:row_at cells p n=Some (assignment b 1 (VExprUniOp VUniNot (node a))) ->
 rd d st a=value 1 1 -> word st b=0.
Proof.
 intros E A. apply (outval _ _ _ _ _ _ E). apply (compute _ _ H _ _ _ _ _ _ E).
 unfold RV.resize,RV.cast,ev,node. cbn [evalExpr]. unfold rd in A. now rewrite A.
Qed.
Lemma choose k n a p i b j :row_at cells 378 n=Some (assignment k 1 (VExprCond (node 127735) (node a) (node b))) ->
 located p i a 1 -> located 13 j b 1 -> rd d st 127735=value 1 1 ->
 word st a=0 -> word st k=0.
Proof.
 intros E D G B Z. pose proof (read0 _ _ _ _ D Z) as V.
 destruct (typed _ _ H _ _ _ _ G) as [M [x [_ W]]]. rewrite W in M.
 apply (outval _ _ _ _ _ _ E). apply (compute _ _ H _ _ _ _ _ _ E).
 unfold RV.resize,RV.cast,ev,node. cbn [evalExpr]. unfold rd in B,V,M. now rewrite B,V,M.
Qed.
Lemma pair_zero: valid st t_reg1 -> forallb (marked t_reg1) [260591;268327]=true ->
 valid st t_pair.
Proof.
 intros F V. change (marked t_reg1 260591 && (marked t_reg1 268327 && true)=true) in V.
 apply andb_true_iff in V as [Q Y]. apply andb_true_iff in Y as [Y _].
 pose proof (read0 260591 5 866 28 ltac:(vm_compute;auto) (F _ Q)) as B.
 pose proof (read0 268327 4 871 1064 ltac:(vm_compute;auto) (F _ Y)) as C.
 pose proof (invert _ 160396 14 333 _ ltac:(vm_compute;reflexivity) B) as X.
 pose proof (invert _ 173303 15 106 _ ltac:(vm_compute;reflexivity) C) as Z.
 exact (more _ _ _ (more _ _ _ F (invert1 _ 158753 58 143 ltac:(vm_compute;reflexivity) X))
  (invert1 _ 158774 64 55 ltac:(vm_compute;reflexivity) Z)).
Qed.
Lemma picks_zero : valid st t_first ->
 forallb (marked t_first) [249677;125698;125985;126287;126547;126861;127137;127411;127721]=true ->
 valid st t_picks.
Proof.
 intros F V. cbn [forallb] in V. repeat rewrite andb_true_iff in V.
 destruct V as (Q & P0 & P1 & P2 & P3 & P4 & P5 & P6 & P7 & _).
 pose proof (read0 249677 7 858 134 ltac:(vm_compute;auto) (F _ Q)) as Y.
 pose proof (invert _ 127735 13 412 _ ltac:(vm_compute;reflexivity) Y) as B.
 pose proof (choose 125709 462 125698 374 37 125083 404 ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) B (F _ P0)) as X0.
 pose proof (more _ _ _ F X0) as G0.
 pose proof (choose 125986 464 125985 374 46 125113 405 ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) B (F _ P1)) as X1.
 pose proof (more _ _ _ G0 X1) as G1.
 pose proof (choose 126293 466 126287 374 55 125178 406 ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) B (F _ P2)) as X2.
 pose proof (more _ _ _ G1 X2) as G2.
 pose proof (choose 126555 468 126547 374 64 125234 407 ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) B (F _ P3)) as X3.
 pose proof (more _ _ _ G2 X3) as G3.
 pose proof (choose 126867 470 126861 375 6 125267 408 ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) B (F _ P4)) as X4.
 pose proof (more _ _ _ G3 X4) as G4.
 pose proof (choose 127147 472 127137 375 15 125297 409 ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) B (F _ P5)) as X5.
 pose proof (more _ _ _ G4 X5) as G5.
 pose proof (choose 127420 474 127411 375 24 125359 410 ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) B (F _ P6)) as X6.
 pose proof (more _ _ _ G5 X6) as G6.
 pose proof (choose 127728 476 127721 375 33 125417 411 ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) B (F _ P7)) as X7.
 pose proof (more _ _ _ G6 X7) as G7.
 exact G7.
Qed.
Lemma bypass x: rd d st 381795=value 8 x ->
 valid st t_middle -> forallb (marked t_middle) [167862;330488]=true ->
 valid st t_external.
Proof.
 intros I F V. cbn [forallb] in V. repeat rewrite andb_true_iff in V. destruct V as (Q & P & _).
 pose proof (read0 167862 1 288 207 ltac:(vm_compute;auto) (F _ Q)) as A.
 pose proof (read0 330488 8 642 666 ltac:(vm_compute;auto) (F _ P)) as B.
 assert (E:row_at cells 643 585=Some (assignment 330489 8 (VExprCond (node 167862) (node 381795) (node 330488))))
  by (vm_compute;reflexivity).
 apply (more _ _ 330489 F). apply (outval _ _ _ _ _ _ E). apply (compute _ _ H _ _ _ _ _ _ E).
 unfold RV.resize,RV.cast,ev,node. cbn [evalExpr]. unfold rd in A,B,I. rewrite A,B,I. reflexivity.
Qed.
End Circuit.
End ResetPipeMux.
