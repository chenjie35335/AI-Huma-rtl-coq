From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import LoadLogic ReadZero.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutBus.
Import Bus.

From Huma Require Import HumaDutExDivTrace.

From Huma Require Import HumaDutStateNextWindow.

From Huma Require Import HumaDutRobDoneTally HumaDutCsrPathFreeHead.
From Huma Require Import HumaDutCsrPathFreePrefix HumaDutCsrPathFreeSnapshot
 HumaDutCsrPathIqVersionRestore HumaDutSpecClock HumaDutSpecRegister HumaDutSpecCheckpoint
 HumaDutSpecRestore HumaDutSpecWire HumaDutSpecSavePins HumaDutSpecSaveWires HumaDutMatchTree
 HumaDutMatchExtract.
Module CsrPathIqRingSnap.
Import CsrPathFreePrefix SpecSavePins SpecCheckpoint StateNextWindow MatchTree.
Definition upto st m:=RobTally.tally (counted st m) 8.
Lemma advanced d st i:observed d st -> (i<8)%nat ->
 bitSlice (contents st (bus i)) 231 238=(head st+upto st (7-i)%nat) mod 128.
Proof.
 intros H I. destruct (SpecSaveWires.data _ I) as (W&U&S).
 change (MatchExtract.cut (contents st (bus i)) 231 7=(head st+upto st (7-i)%nat) mod 128).
 rewrite (MatchExtract.extract st _ 231 7 _ 0 W ltac:(lia) ltac:(lia) ltac:(lia) (CsrPathFreeSnapshot.width _ I)).
 set (m:=(7-i)%nat). unfold MatchExtract.cut.
 rewrite StqWrite.cut_zero,(CsrPathFreePrefix.advanced _ _ H m ltac:(lia)) by lia.
 change (2^7) with 128. rewrite Zmod_mod. reflexivity.
Qed.
Theorem restore init env s q t m:
 DutTrace.legal init env s (S q) -> ExDivTrace.rst env q=true ->
 flag (fst(s q)) 89879=false -> flag (fst(s q)) 236994=true -> (m<8)%nat ->
 CsrPathIqVersionRestore.saved env s q t (7-m)%nat ->
 head (fst(s(S q)))=(head (fst(s t))+upto (fst(s t)) m) mod 128.
Proof.
 intros L R F X M (T&I&B&E&Y&N). rewrite (CsrPathFreeHead.step _ _ _ _ L),R.
 unfold CsrPathFreeHead.advance. rewrite F,X. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ t P ltac:(lia))) as [e G].
 assert (Q:(number (fst(s q))<32)%nat).
 { pose proof (proj1 (SpecRestore.address _ _ H)) as D.
   change (0<=word (fst(s q)) 236989<32) in D. unfold number. lia. }
 assert (W:event env s (number (fst(s q))) t=
   Some (word (fst(s t)) (id (SpecRegister.payload (SpecRegister.row (number (fst(s q)))))))).
 { unfold event. cbv zeta. rewrite B. cbn beta iota. destruct (flag (fst (s t)) (id (SpecRegister.enable (SpecRegister.row (number (fst(s q))))))) eqn:J;[reflexivity|].
   discriminate E. }
 unfold CsrPathFreeHead.branch. rewrite (SpecRestore.lookup _ _ H SpecWire.correct).
 change (bitSlice (SpecClock.old (fst(s q)) (number (fst(s q)))) 231 238=(head (fst(s t))+upto (fst(s t)) m) mod 128).
 destruct q;[lia|]. rewrite (content _ _ _ _ _ P Q),(latest_save _ _ _ _ _ _ (proj2 T) W N),
   (CsrPathIqVersionRestore.payload _ _ G _ _ Q I Y),(advanced _ _ _ G I).
 replace (7-(7-m))%nat with m by lia. reflexivity.
Qed.
End CsrPathIqRingSnap.
