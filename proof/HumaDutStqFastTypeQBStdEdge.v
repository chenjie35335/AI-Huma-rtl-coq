From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import Bus LoadLogic ReadZero.
From Huma Require Import HumaDutCapture.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchFtqLogic.

From Huma Require Import HumaDutMatchPipeEdge.
From Huma Require Import HumaDutReclaim.

From Huma Require Import HumaDutStqFastTypeQBStdTree HumaDutStqFastTypeQBStdBus.
Import StqFastTypeQBStdTree.
Module B165 := StqFastTypeQBStdBus.
From Huma Require Import HumaDutStqFastTypeQBStdSlots HumaDutStqFastTypeQBStdCond HumaDutStqFastTypeQBStdWrite
 HumaDutStqFastTypeQBStdExpose HumaDutStqFastTypeQBStdWire HumaDutStqFastTypeQBStdCause HumaDutMatchDiagTrace.
From Huma Require Import HumaDutStqFastTypeQPlain.
Module StqFastTypeQBStdEdge.
Import StqFastTypeQBStdSlots StqFastTypeQBStdCond StqFastTypeQBStdWire StqFastTypeQBStdCause.
Local Opaque current stages.
Definition update st i:=flag st (id (enable (item i))).
Definition chosen st i:=word st (id (cell127 i))=1.
Lemma edge start env s j i :
 DutTrace.legal start env s (S j) -> (i<16)%nat ->
 let st:=fst (s j) in chosen (fst (s (S j))) i ->
 MatchDecodeBus.powered (env j)=true /\
 (if update st i then hit st (StqFastTypeQBStdWrite.ports i) 127 else chosen st i).
Proof.
 intros L I st Y. destruct (wires i I) as (E & W & D & V & F & R).
 destruct (DutEdge.at_edge _ _ _ _ L) as [e [G U]].
 pose proof (Capture.capture _ _ _ G U _ _ _ R) as A.
 set (a:=item i) in *.
 change (word (fst (s (S j))) (id (cell127 i))=bitSlice (word st (id (dst a))) 127 (127+1)) in A.
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H P]].
 pose proof (MatchDecodeBus.mask d st _ _ _ 165 _ _ _ H P F ltac:(lia) (B165.evaluate d st _ H V)) as M.
 unfold chosen in Y. rewrite A,M in Y. destruct (MatchDecodeBus.powered _);[|discriminate Y].
 split;[reflexivity|].
 apply Z.eqb_eq in Y. rewrite Reclaim.extract in Y by lia.
 pose proof (B165.slice d st (bus a) 70 95 _ H V ltac:(lia) ltac:(lia) ltac:(cbn;lia) eq_refl) as S0.
 change (bitSlice (B165.val st (bus a)) 70 (70+95)= bitSlice (word st (id (result a))) 70 (70+95)) in S0.
 assert (B:Z.testbit (word st (id (result a))) 127=true).
 { pose proof (f_equal (fun z=>Z.testbit z 57) S0) as Z. cbv beta in Z.
   rewrite !MatchDiagTrace.slice_bits in Z by lia. exact (eq_trans (eq_sym Z) Y). }
 destruct (row _ I) as [[X N] _].
 pose proof (B165.evaluate d st _ H X) as T. rewrite N in T.
 rewrite (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux d st H _ _ _ 165 _ _ _ _ _ _ D ltac:(lia)
   (tap_bit _ _ H _ _ _ E) (PhysicalPc.get d st H _ _ _ _ W) T)) in B.
 unfold update. fold a. fold st in B. destruct (flag st (id (enable a)));[exact B|].
 exact (StqFastTypeQBStdExpose.row_value _ _ H i I B).
Qed.

Theorem clear start env s j i :
 DutTrace.legal start env s (S j) -> (i<16)%nat -> StqFastTypeQPlain.no_atomic s (S j) ->
 chosen (fst (s (S j))) i -> False.
Proof.
 induction j as [|j IH];intros L I N Y;destruct (edge _ _ _ _ _ L I Y) as [R A].
 - rewrite (MatchPipeEdge.begin_reset _ _ _ _ L) in R;discriminate.
 - pose proof (DutEdge.previous _ _ _ _ L) as P.
   destruct (update _ _) eqn:D.
   + exact (writing _ _ _ _ _ P I N A).
   + exact (IH P I ltac:(intros t k B;apply N;lia) A).
Qed.
End StqFastTypeQBStdEdge.
