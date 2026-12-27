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
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import Bus LoadLogic ReadZero.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutMatchPipe HumaDutMatchExtract HumaDutStqWrite.

From Huma Require Import HumaDutMatchPath HumaDutMatchReplay.

Import StqWrite.
From Huma Require Import HumaDutStqFastTypeQOrigin.
From Huma Require Import HumaDutStqFastTypeQPlain.

From Huma Require Import HumaDutStqFastTypeQOpClass.

From Huma Require Import HumaDutStqFastTypeQOpClass.

From Huma Require Import HumaDutMatchPath.

From Huma Require Import HumaDutStqFastTypeQBPayload.

From Huma Require Import HumaDutStqFastTypeQOrigin.

From Huma Require Import HumaDutStqFastTypeQBDMux HumaDutStqFastTypeQBDSample.
From Huma Require Import HumaDutStqFastTypeQBDReadAt HumaDutStqFastTypeQBDFields
 HumaDutStqFastTypeQBDFlow HumaDutMatchPipe HumaDutMatchExtract HumaDutGprPermitTree
 HumaDutGprPermitPins HumaDutMatchReplay.
From Huma Require Import HumaDutStqFastTypeQBDOrigin HumaDutStqFastTypeQBDReadAt
 HumaDutStqFastTypeQBDMux HumaDutStqFastTypeQBDRat HumaDutStqFastTypeQOpClass
 HumaDutStqFastTypeQPlain.
Module StqFastTypeQBDDecoded.

Import MatchExtract MatchPipe StqFastTypeQBDSample StqFastTypeQBPayload StqFastTypeQBDFlow.
Lemma kind start env s j i a b :
 DutTrace.legal start env s j -> StqFastTypeQPlain.no_atomic s j -> span env s j i a b ->
 StqFastTypeQOrigin.kind (fst(s a)) b=6.
Proof.
 intros L N [_ [T [[A [W _]] _]]].
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ a L ltac:(lia))) as [d H].
 pose proof (StqFastTypeQOpClass.request d _ _ H A) as V.
 assert (X:StqFastTypeQOrigin.kind (fst(s a)) b<>18) by exact (N a b ltac:(lia) A W).
 apply Z.eqb_neq in X. rewrite W,X,andb_false_l,orb_false_r in V. symmetry in V. now apply Z.eqb_eq in V.
Qed.
Lemma links b:(b<8)%nat ->
 dec Rd b=ReadZero.id (StqFastTypeQBDRat.addr b) /\ dec Fp b=ReadZero.id (StqFastTypeQBDMux.floating b) /\
 atwidth (StqFastTypeQBDMux.floating b) 1.
Proof. intro I. do 8 (destruct b;[vm_compute;repeat constructor|]);lia. Qed.
Theorem decoded start env s j i a b r p :
 DutTrace.legal start env s j -> (i<8)%nat -> StqFastTypeQPlain.no_atomic s j ->
 span env s j i a b -> sampling env s a b r p ->
 StqFastTypeQBDReadAt.decoded (fst(s p)) b (MatchReplay.dispatched s j i).
Proof.
 intros L I N B W. pose proof (kind _ _ _ _ _ _ _ L N B) as K.
 destruct (StqFastTypeQBDOrigin.original _ _ _ _ _ _ _ _ _ L I B K W) as [A X].
 pose proof (proj1 (proj1 (proj2 (proj2 (proj1 B))))) as J.
 pose proof (proj1 (proj2 B)) as U. pose proof (proj1 W) as T.
 pose proof (MatchPath.earlier _ _ _ _ p L ltac:(lia)) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ r L ltac:(lia))) as [e G].
 destruct (StqFastTypeQBDFields.fields _ _ G _ J A) as [Y Z].
 pose proof (sampled _ _ _ _ _ Rd _ P J (proj1 (proj2 (proj2 (proj2 W))))) as D.
 pose proof (sampled _ _ _ _ _ Fp _ P J (proj1 (proj2 (proj2 (proj2 W))))) as F.
 destruct (links _ J) as (M&R&V). unfold db,raw,slice,single in D,F. cbn [pin_id lo length] in D,F.
 unfold cut in D,F. rewrite M,Y,X,!StqWrite.cut_zero in D by lia. rewrite R,Z,!StqWrite.cut_zero in F by lia.
 pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ (proj1 (proj2 (StqFastTypeQBDRat.cert _ J))))) as Q.
 rewrite (Z.mod_small _ _ Q) in D. rewrite (Z.mod_small _ _ (proj1 (PhysicalPc.get _ _ H _ _ _ _ V))) in F.
 split.
 - rewrite Z.mod_small in D;[exact D|].
   rewrite <- X. pose proof (proj1 (good_tap _ _ G 5 (ReadZero.t (GprPermitTree.queue (GprPermitPins.port b)) 43 31) ltac:(lia)
    ltac:(split;[exact (proj1 (GprPermitPins.each _ J))|cbn [ReadZero.t offset size];lia]))) as S. lia.
 - intro. unfold flag. rewrite F. reflexivity.
Qed.
End StqFastTypeQBDDecoded.
