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
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutArbKill.

From Huma Require Import HumaDutCapture HumaDutExLoadResponse.
From Huma Require Import HumaDutPipelineWriteBits HumaDutPipelineWriteReq HumaDutPipelineWriteValid
 HumaDutPipelineWriteAgain HumaDutPipelineWriteFeedback.
Import PipelineWriteBits PipelineWriteReq PipelineWriteValid.

From Huma Require Import HumaDutPipelineRetryEntry.
Import PipelineWriteFeedback PipelineRetryEntry.
From Huma Require Import HumaDutPipelineRetry HumaDutPipelineWriteHistory HumaDutPipelineWriteCache
 HumaDutPipelineWritePort HumaDutRobFlags HumaDutWbRobRetained.
Import WbRobRetained PipelineWriteHistory.
From Huma Require Import HumaDutPipelineRetryCause HumaDutPipelineRetryPrior HumaDutPipelineWriteHandoff HumaDutPipelineWriteSpell HumaDutPipelineWritePower.
Module PipelineRetryKept.
Import PipelineRetryCause.
Lemma clear_pf init env s j i q:DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 current (fst(s(S j))) i q ->
 (pick (fst(s(S j))) 1 (PipelineWriteCache.slice1 prefetch i)=?1)=false.
Proof.
 intros L I [B P]. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 rewrite (PipelineRetryPrior.filtered _ _ _ _ _ L I (PipelineWritePower.slot _ _ _ _ _ L I B)).
 destruct (PipelineWriteReq.checked _ I) as (R&X&Q&W&_).
 pose proof (Capture.capture _ _ _ H U _ _ _ R) as S0.
 change (word (fst(s(S j))) (id (PipelineWriteCache.slot i))=word (fst(s j)) (id (data (row i)))) in S0.
 rewrite S0,(ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ 2147483648 _ ltac:(lia) X
   (RobFlags.bit_at _ _ H _ Q) ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ W))) in P.
 destruct (pick (fst(s j)) 1 (pf i)=?1);[|reflexivity].
 exfalso. assert (D0:~PipelineWritePort.packet 2147483648 q) by (intros [D _];vm_compute in D;discriminate D). exact (D0 P).
Qed.
Lemma asleep init env s j i q:DutTrace.legal init env s j -> (14<=i<18)%nat -> (0<j)%nat ->
 PipelineWriteHandoff.asleep (fst(s j)) i q -> issue (fst(s j)) i=true.
Proof.
 destruct j as [|j];[lia|]. intros L I J [C Y].
 pose proof (clear_pf _ _ _ _ _ _ L I C) as PF.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (check _ I) as (_&_&_&_&G&V&X&Z0).
 destruct (PipelineWriteAgain.verify _ I) as (_&A&_&_&_&_&F&W&_&K&M&N&_).
 pose proof (logical _ _ H _ _ _ _ _ G (tap7 _ _ _ _ H I W)
   (tap_bit _ _ H _ _ _ (width_of _ _ _ A))) as R.
 pose proof (logical _ _ H _ _ _ _ _ N (tap7 _ _ _ _ H I F)
   (invert _ _ H _ _ _ Z0 (RobFlags.bit_at _ _ H _ X))) as T.
 rewrite (ReadRoute.bit_value _ _ _ _
   (logical _ _ H _ _ _ _ _ K T (ArbKill.invert _ _ H _ _ _ _ _ V R))),PF in Y. pose proof (proj1 C) as B. unfold busy in B. rewrite B in Y.
 change (negb (rewind (fst(s(S j))) i && issue (fst(s(S j))) i)=false) in Y.
 exact (proj2 (andb_prop _ _ (proj1 (negb_false_iff _) Y))).
Qed.
Theorem stored_at init env s j i q:DutTrace.legal init env s j -> (14<=i<18)%nat -> (0<j)%nat ->
 PipelineWriteHandoff.kept (fst(s j)) i q -> stored (fst(s j)) i q.
Proof.
 intros L I J [A|A];[left;exact A|right].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 exact (conj (proj2 (PipelineWriteAgain.replay _ _ _ H I (asleep _ _ _ _ _ _ L I J A))) (proj1 A)).
Qed.
Theorem kept init env s j i q:DutTrace.legal init env s j -> (14<=i<18)%nat -> (0<j)%nat ->
 PipelineWriteHandoff.kept (fst(s j)) i q -> PipelineRetry.pending (fst(s j)) i=true.
Proof.
 intros L I J A. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 exact (occupancy _ _ H i q I (stored_at _ _ _ _ _ _ L I J A)).
Qed.
Theorem trail_at init env s j i q k:DutTrace.legal init env s j -> (14<=i<18)%nat ->
 PipelineWriteSpell.blocked env s i q k j -> trail s i q k j.
Proof.
 intros L I [[K [_ [A _]]] [_ [T V]]]. split;[lia|]. split;[exact A|].
 intros t U. exact (stored_at _ _ _ _ i q (prefix _ _ _ _ t L ltac:(lia)) I ltac:(lia) (proj1 (V _ U))).
Qed.
End PipelineRetryKept.
