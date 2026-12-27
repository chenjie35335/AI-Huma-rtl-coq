From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutExMulCapture HumaDutStqWrite.

From Huma Require Import HumaDutPipelineWakeDivPick HumaDutPipelineWakeDivSelect
 HumaDutMatchDecodeBus HumaDutNpcDeepLdIqTagBits HumaDutStqFastTypeQBClear.
From Huma Require Import HumaDutPipelineWakeDivPins.
From Huma Require Import HumaDutPipelineWakeDivGo HumaDutPipelineWakeDivData.
From Huma Require Import HumaDutTrace.
Module PipelineWakeDivEdge.
Import ExMulCapture PipelineWakeDivPick PipelineWakeDivPins PipelineWakeDivData.
Definition valid st b:=flag st (id (live b)).
Definition time st b:=word st (id (count b)).
Definition tag st b:=word st (id (dst b)).
Definition mask st b:=word st (id (mask_ b)).
Definition masked st b after src :=
 (flag st 236994=true -> Z.land src (word st 165934)=0) /\
 forall i,0<=i<32 -> Z.testbit (mask after b) i=Z.testbit src i && negb (StqFastTypeQBClear.cleared st i).
Lemma edge init env s q b :
 DutTrace.legal init env s (S q) ->
 let st:=fst(s q) in let after:=fst(s(S q)) in valid after b=true ->
 MatchDecodeBus.powered (env q)=true /\ flag st 89879=false /\
 ((PipelineWakeDivSelect.picked st b /\
   time after b=StqWrite.cut (word st (id (mux b))) 0 4 /\
   tag after b=StqWrite.cut (word st (id (mux b))) 36 7 /\
   masked st b after (StqWrite.cut (word st (id (mux b))) 4 32)) \/
 (valid st b=true /\ time st b<>0 /\ time after b=time st b-1 /\
   tag after b=tag st b /\ masked st b after (mask st b))).
Proof.
 intros L st after A.
 destruct (DutEdge.at_edge _ _ _ _ L) as [a [J U]].
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H R]].
 fold st after in A. fold st in H,R,J,U. fold after in U.
 destruct (fields b) as (O&T&C&M&D&V&W&X&Y&Z&N&F&G&I&P).
 destruct (control b) as (_&_&_&_&_&_&_&_&Next&_).
 pose proof (clk _ _ _ _ 1 _ _ _ _ H J U R ltac:(lia) (width_of _ _ _ Next) Z) as B.
 unfold valid,flag in A. rewrite B in A. destruct (MatchDecodeBus.powered _) eqn:Pow;[|discriminate].
 split;[reflexivity|].
 destruct (PipelineWakeDivGo.allowed _ _ b H A) as (E&Q&S0).
 split;[exact E|].
 pose proof (clk _ _ _ _ 4 _ _ _ _ H J U R ltac:(lia) (width_of _ _ _ N) W) as C0.
 pose proof (clk _ _ _ _ 7 _ _ _ _ H J U R ltac:(lia) (width_of _ _ _ F) X) as D0.
 pose proof (clk _ _ _ _ 32 _ _ _ _ H J U R ltac:(lia) (width_of _ _ _ P) Y) as M0.
 rewrite (pick_field _ _ b _ 4 0 _ H ltac:(lia) ltac:(lia) ltac:(lia) (width_of _ _ _ I) N) in C0.
 rewrite (pick_field _ _ b _ 7 36 _ H ltac:(lia) ltac:(lia) ltac:(lia) D F) in D0.
 assert (Z0:masked st b after (word st (id (nm b)))).
 { split;[exact Q|]. intros i B0. unfold mask. rewrite M0.
   assert (Proper:proper 32 (direct (nm b) 32)) by (split;[exact (width_of _ _ _ G)|vm_compute;auto]).
   exact (NpcDeepLdIqTagBits.masked _ _ H _ _ i Proper P B0). }
 rewrite (pick_field _ _ b _ 32 4 _ H ltac:(lia) ltac:(lia) ltac:(lia) M G) in Z0.
 destruct (flag st (id (any_ b))) eqn:J0.
 - left. exact (conj (PipelineWakeDivSelect.selected _ _ _ H J0) (conj C0 (conj D0 Z0))).
 - destruct S0 as [S0|[S0 S1]];[discriminate|right].
   rewrite (decrement _ _ b H S1) in C0. exact (conj S0 (conj S1 (conj C0 (conj D0 Z0)))).
Qed.
End PipelineWakeDivEdge.
