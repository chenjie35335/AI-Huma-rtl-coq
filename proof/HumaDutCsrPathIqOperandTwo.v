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

From Huma Require Import HumaDutMatchPath.

Import StqWrite.

From Huma Require Import HumaDutMatchPath.

From Huma Require Import HumaDutStqFastTypeQBDSample.
From Huma Require Import HumaDutStqFastTypeQBDReadAt HumaDutStqFastTypeQBDFields
 HumaDutStqFastTypeQBDFlow HumaDutMatchPipe HumaDutMatchExtract HumaDutGprPermitTree
 HumaDutGprPermitPins.
From Huma Require Import HumaDutStqFastTypeQBDOrigin HumaDutStqFastTypeQBDReadAt
 HumaDutStqFastTypeQBDRat.
From Huma Require Import HumaDutEdge HumaDutStqFastTypeQBDDecoded HumaDutMatchDecodeBus
 HumaDutGprPositiveFields HumaDutStqFastTypeQBDFloatPins HumaDutWbRobOrdinary HumaDutGprOriginMatch.
Module CsrPathIqOperandTwo.
Import MatchExtract MatchPipe StqFastTypeQBDSample StqFastTypeQBDFlow StqFastTypeQBDOrigin MatchDecodeBus.
Theorem decoded start env s t b r p :
 DutTrace.legal start env s (S t) -> (b<8)%nat -> sampling env s (S t) b r p ->
 cut (WbRobOrdinary.packet s t b) 8 1=0 ->
 StqFastTypeQBDReadAt.decoded (fst(s p)) b (GprOriginMatch.insn (WbRobOrdinary.packet s t b)).
Proof.
 intros L J W B.
 pose proof (proj1 W) as T. pose proof (DutEdge.previous _ _ _ _ L) as O.
 destruct (hold _ _ _ _ _ _ _ O J W) as [Z C].
 change (Fault.wb (fst(s t)) b=0) in B.
 rewrite C,(fault _ _ _ p b r (MatchPath.earlier _ _ _ _ p L ltac:(lia)) J (proj1 (proj2 (proj2 (proj2 W))))) in B.
 pose proof (proj1 (StqFastTypeQBDFloatPins.each _ J)) as M.
 set (q:=GprPermitTree.queue (GprPermitPins.port b)) in *.
 assert (A:GprPositiveFields.fault (fst(s r)) q=0).
 { unfold GprPositiveFields.fault,pick,ReadZero.t. cbn [offset Bus.key]. rewrite M. exact B. }
 assert (X:pick (fst(s r)) 5 (ReadZero.t q 43 31)=bitSlice (GprOriginMatch.insn (WbRobOrdinary.packet s t b)) 20 25).
 { unfold pick,ReadZero.t. cbn [offset Bus.key]. rewrite M.
   change (cut (word (fst(s r)) (queue_key b)) 31 5=bitSlice (inst s t b) 20 25).
   rewrite Z. symmetry. exact (nested (word (fst(s r)) (queue_key b)) 11 32 20 5 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). }
 clear Z M. unfold q in X.
 pose proof (MatchPath.earlier _ _ _ _ p L ltac:(lia)) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ r L ltac:(lia))) as [e G].
 destruct (StqFastTypeQBDFields.fields _ _ G _ J A) as [Y Z].
 pose proof (sampled _ _ _ _ _ Rd _ P J (proj1 (proj2 (proj2 (proj2 W))))) as D.
 pose proof (sampled _ _ _ _ _ Fp _ P J (proj1 (proj2 (proj2 (proj2 W))))) as F.
 destruct (StqFastTypeQBDDecoded.links _ J) as (M&R&V). unfold db,raw,slice,single in D,F. cbn [pin_id lo length] in D,F.
 unfold cut in D,F. rewrite M,Y,X,!StqWrite.cut_zero in D by lia. rewrite R,Z,!StqWrite.cut_zero in F by lia.
 pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ (proj1 (proj2 (StqFastTypeQBDRat.cert _ J))))) as Q.
 rewrite (Z.mod_small _ _ Q) in D. rewrite (Z.mod_small _ _ (proj1 (PhysicalPc.get _ _ H _ _ _ _ V))) in F.
 split.
 - rewrite Z.mod_small in D;[exact D|].
   rewrite <- X. pose proof (proj1 (good_tap _ _ G 5 (ReadZero.t (GprPermitTree.queue (GprPermitPins.port b)) 43 31) ltac:(lia)
    ltac:(split;[exact (proj1 (GprPermitPins.each _ J))|cbn [ReadZero.t offset size];lia]))) as S. lia.
 - intro. unfold flag. rewrite F. reflexivity.
Qed.
End CsrPathIqOperandTwo.
