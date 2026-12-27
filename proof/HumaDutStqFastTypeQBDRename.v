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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import Bus LoadLogic ReadZero.
From Huma Require Import HumaDutCapture.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic.

From Huma Require Import HumaDutMatchPipeEdge.

From Huma Require Import HumaDutMatchPipeEdge.
From Huma Require Import HumaDutStqFastTypeQBDTag HumaDutMatchTree HumaDutMatchExtract HumaDutMatchPipe HumaDutMatchRename HumaDutMatchDecodeBus HumaDutMatchPipeEdge HumaDutMatchFtqLogic HumaDutCapture HumaDutPc.
Module StqFastTypeQBDRename.

Import MatchTree MatchExtract MatchPipe MatchDecodeBus MatchPipeEdge StqFastTypeQBDTag.
Definition taps:=[(ReadZero.L 182965 271 14);(ReadZero.L 182984 513 217);(ReadZero.L 182992 517 325);(ReadZero.L 183025 519 147);(ReadZero.L 183045 521 268);(ReadZero.L 183075 523 190);(ReadZero.L 183101 524 353);(ReadZero.L 183117 525 270)].
Definition input_tap i:=nth i taps (ReadZero.L 0 0 0).
Lemma pins i : (i<8)%nat ->
 let t:=input_tap i in let p:=rename_stage i in
 r_ff 7 (operand i) i 147 /\
 seek (fresh p) 147 7=Some (ReadZero.id t,0) /\ seek (stale p) 147 7=Some (operand i,0) /\
 located (ReadZero.page t) (ReadZero.idx t) (ReadZero.id t) 7 /\ located 848 (Z.to_nat (operand i-234641)) (operand i) 7.
Proof. do 8 (destruct i;[intro;vm_compute;repeat constructor;discriminate|]);lia. Qed.
Definition selected st i:=word st (ReadZero.id (input_tap i)).
Theorem step start env s j i :
 DutTrace.legal start env s (S j) -> (i<8)%nat ->
 let st:=fst(s j) in tag s (S j) i =
 if powered (env j) then if take_rename st then selected st i else tag s j i else 0.
Proof.
 intros L I st. destruct (pins _ I) as (P&X&Y&A&B).
 destruct (DutEdge.at_edge _ _ _ _ L) as [d0 [H0 U]].
 pose proof (Capture.capture _ _ _ H0 U _ _ _ P) as E.
 change (tag s (S j) i=MatchExtract.cut (word st (in_key i)) 147 7) in E. rewrite E.
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H R]]. fold st in H,R.
 destruct (MatchDecodeBus.certified i I) as (_&_&_&_&_&_&_&_&T&J).
 rewrite (MatchDecodeBus.mask _ _ _ _ _ _ _ _ _ H R T ltac:(lia) (PhysicalPc.get d st H _ _ _ _ J)).
 destruct (powered _);[|reflexivity].
 pose proof (proj1 (Forall_forall _ _) MatchRename.certified_all _ (@nth_In stage i MatchRename.stages MatchRename.s0 I)) as C.
 change (MatchPipe.correct 212 180 118 223849 (rename_stage i)) in C.
 destruct C as [[D [W [V _]]] [K G]].
 pose proof (MatchTree.evaluate _ _ _ H K) as M. rewrite W in M.
 pose proof (MatchTree.evaluate _ _ _ H G) as Q. rewrite V in Q.
 pose proof (MatchFtqBus.same _ _ _ _ _
    (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ D ltac:(lia)
     (LoadLogic.tap_bit d st H 223849 453 15 ltac:(vm_compute;auto)) M Q)) as Z.
 rewrite Z. unfold take_rename. destruct (LoadLogic.flag st 223849).
 - exact (MatchExtract.full _ _ _ 147 7 _ H K ltac:(lia) ltac:(lia) ltac:(lia) X (proj1 (PhysicalPc.get d st H _ _ _ _ A))).
 - exact (MatchExtract.full _ _ _ 147 7 _ H G ltac:(lia) ltac:(lia) ltac:(lia) Y (proj1 (PhysicalPc.get d st H _ _ _ _ B))).
Qed.
End StqFastTypeQBDRename.
