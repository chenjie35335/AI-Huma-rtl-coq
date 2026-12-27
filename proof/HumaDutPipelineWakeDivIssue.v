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
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutStqFastTypeQBHeldFeedback.

From Huma Require Import HumaDutPipelineWakeDivPick HumaDutPipelineWakeDivSelect.

From Huma Require Import HumaDutStqFastTypeQBWakePlans HumaDutStqFastTypeQBWakeClass
 HumaDutStqFastTypeQBWakeEmit HumaDutStqFastTypeQBHeldDecode HumaDutGprIqLayout
 HumaDutCsrPathRowLaunch HumaDutStqFastTypeQBHeldDest.
From Huma Require Import HumaDutStqFastTypeQBWakePortAlu.
Module PipelineWakeDivIssue.
Import PipelineWakeDivPick PipelineWakeDivSelect StqFastTypeQBWakePlans StqFastTypeQBWakeClass.
Definition accepted st u := (u=1 \/ u=3)%nat /\ flag st (CsrPathRowLaunch.emit u)=true /\ category st u=15 /\ StqWrite.cut (word st (GprIqLayout.arg u)) 126 1=1.
Definition bits st u :=StqWrite.cut (word st (GprIqLayout.arg u)) 38 32.
Definition dest:=StqFastTypeQBHeldDest.dest.
Lemma request d st u l : observed d st -> (u=1 \/ u=3)%nat ->
 drives l 1 (la (op (matchbit u)) (op (divi u))) -> flag st (id l)=true -> accepted st u.
Proof.
 intros H U F Y. assert (I:(u<6)%nat) by lia.
 destruct (StqFastTypeQBHeldFeedback.high _ _ H _ _ _ F
   ltac:(destruct U as [->| ->];vm_compute;auto) (width_of _ _ _ (proj1 (proj2 (StqFastTypeQBWakeClass.pins _ I)))) Y) as [M C].
 rewrite (ReadRoute.bit_value _ _ _ _ (StqFastTypeQBHeldDecode.decode _ _ _ 15 _ H
   (proj1 (circuit _ I)) ltac:(lia) (proj1 (proj2 (StqFastTypeQBWakeClass.pins _ I))))) in C.
 apply Z.eqb_eq in C.
 split;[exact U|]. split;[exact (StqFastTypeQBWakeEmit.receive _ _ _ H I M)|]. split;[exact C|].
 pose proof (proj2 (StqFastTypeQBWakePortAlu.received _ _ _ H I M)) as E.
 destruct U as [->| ->];exact E.
Qed.
Lemma fields a b : 0<=a<128 -> 0<=b<2^32 ->
 let t:=parts a (parts b 15 32 4) 7 36 in
 StqWrite.cut t 0 4=15 /\ StqWrite.cut t 36 7=a /\ StqWrite.cut t 4 32=b.
Proof.
 intros A B t. unfold t. rewrite !StqWrite.cut_split by lia.

 rewrite Z.ltb_irrefl. rewrite !StqWrite.cut_split by lia. change (15=15 /\ StqWrite.cut a 0 7=a /\ StqWrite.cut b 0 32=b).
 rewrite !StqWrite.cut_zero by lia. change (15=15 /\ a mod 128=a /\ b mod 2^32=b). now rewrite (Z.mod_small _ _ A),(Z.mod_small _ _ B).
Qed.
Lemma sent d st b : observed d st -> picked st b ->
 let z:=word st (id (mux b)) in
 exists u,accepted st u /\ StqWrite.cut z 0 4=15 /\ StqWrite.cut z 36 7=dest st u /\ StqWrite.cut z 4 32=bits st u.
Proof.
 intros H [[X T]|[X T]] z;unfold z;rewrite T.
 - exists 1%nat. split;[exact (request _ _ 1%nat (L 7250 507 243) H ltac:(lia) ltac:(vm_compute;reflexivity) X)|].
   exact (fields _ _ (bitSlice_bounds 158 165 (word st 16463)) (bitSlice_bounds 38 70 (word st 16463))).
 - exists 3%nat. split;[exact (request _ _ 3%nat (L 7265 507 314) H ltac:(lia) ltac:(vm_compute;reflexivity) X)|].
   exact (fields _ _ (bitSlice_bounds 158 165 (word st 16780)) (bitSlice_bounds 38 70 (word st 16780))).
Qed.
End PipelineWakeDivIssue.
