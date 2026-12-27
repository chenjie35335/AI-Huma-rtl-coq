From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutEdge.
Import Bus LoadLogic.
From Huma Require Import HumaDutCapture.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchExtract.
From Huma Require Import HumaDutGprOriginMatch.

From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchReplay.

From Huma Require Import HumaDutPipelineDut.
Import PipelineDut.
From Huma Require Import HumaDutCsrPathIqRs1 HumaDutCsrPathIqZeroDecode HumaDutCsrPathIqZeroRename HumaDutCsrPathIqSrcRead HumaDutGprIqGrant HumaDutWbRobRetained.
Module CsrPathIqZeroIssue.
Import MatchExtract MatchDecodeBus CsrPathIqZeroDecode CsrPathIqRs1.
Lemma decoded_ok init env s j i :
 DutTrace.legal init env s (S j) -> (i<8)%nat ->
 let st:=fst(s(S j)) in safe (fst (fst (decoded st i))) (db st i).
Proof. intros L I st Z. exact (CsrPathIqZeroRename.zero _ _ _ _ _ L I (CsrPathIqZeroDecode.decoded_ok _ _ _ _ _ L I Z)). Qed.
Lemma sent start env s j i : DutTrace.legal start env s j -> (i<8)%nat ->
 let z:=word (fst (s j)) (in_key i) in safe (GprOriginMatch.insn z) (cut z 154 7).
Proof.
 intros L I. change (safe (fst (fst (MatchLatch.packet (word (fst (s j)) (in_key i))))) (wb (fst (s j)) i)).
 pipeline_stage j L k Prev take_rename.
   rewrite (input_rename _ _ _ _ _ L I),(dispatch _ _ _ _ _ L I).
 pipeline_cases Prev j Hold zero.
 - exact (decoded_ok _ _ _ _ _ L I).
 - specialize (Hold eq_refl).
   rewrite (latchR _ _ _ _ _ L I).
   match goal with |- safe _ ?k => change (safe (fst (fst (renamed (MatchReplay.at_cycle s (S j)) i))) k) end.
   rewrite (MatchPipeEdge.rename _ _ _ _ _ L I). exact Hold.
Qed.
Theorem issued init env s t m j k :
 DutTrace.legal init env s j -> (m<8)%nat ->
 (forall q,(S t<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true) ->
 GprIqGrant.route s t m j k ->
 bitSlice (GprOriginMatch.insn (word (fst(s t)) (in_key m))) 15 20=0 ->
 cut (word (fst(s j)) k) 151 7=0.
Proof.
 intros L I Run G Z.
 pose proof (proj1 (CsrPathIqSrcRead.issued _ _ _ _ _ _ _ L I Run G)) as X.
 destruct G as (x&b&l&[N _]&_). rewrite X.
 pose proof (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) as P.
 pose proof (sent _ _ _ _ _ (DutEdge.previous _ _ _ _ P) I Z) as S0.
 destruct (DutEdge.at_edge _ _ _ _ P) as [d [H Y]].
 exact (eq_trans (Capture.capture _ _ _ H Y _ _ _ (proj2 (proj2 (layout _ I)))) S0).
Qed.
End CsrPathIqZeroIssue.
