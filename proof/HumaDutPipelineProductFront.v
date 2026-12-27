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
From Huma Require Import HumaDutEdge.
From Huma Require Import HumaDutLoadCore.
Import Bus LoadLogic.
From Huma Require Import HumaDutPrfEdge.
Import PrfEdge.

From Huma Require Import HumaDutCapture.

From Huma Require Import HumaDutStqFastTypeQBHeldMul0 HumaDutStqFastTypeQBHeldMul2
 HumaDutStqFastTypeQBHeldDrain0 HumaDutStqFastTypeQBHeldDrain2 HumaDutStqFastTypeQBHeldPush0
 HumaDutStqFastTypeQBHeldPush2 HumaDutExMulReady HumaDutExMulAccept HumaDutExMulInsert.

Module PipelineProductFront.
Module M0.
Import StqFastTypeQBHeldDrain0 StqFastTypeQBHeldMul0.
Lemma front init env s j :
 DutTrace.legal init env s (S j) -> DutTrace.signal (env j) reset_n_id 1 1 -> (0<j)%nat ->
 flag (fst(s(S j))) 56672=true ->
 flag (fst(s(S j))) 56645=true /\ ExMulInsert.injected (fst(s j)) ExMulInsert.slot00.
Proof.
 intros L N B D.
 pose proof (proj1 (maintained _ _ _ _ L ltac:(lia))) as G.
 destruct (Frame.at_edge _ _ _ _ L) as [e E].
 split.
 { destruct (flag (fst(s(S j))) 56645) eqn:R;[reflexivity|]. rewrite (proj1 (idle _ _ E G R)) in D. discriminate. }
 pose proof (proj2 (clear _ _ E G) D) as M.
 pose proof (DutEdge.previous _ _ _ _ L) as U.
 pose proof (PrfEdge.running _ _ _ _ L N) as T.
 pose proof T as (d&h&H&_&R&Q&P).
 pose proof (proj1 (clear _ _ H (proj1 (maintained _ _ _ _ U B)))) as K.
 destruct (StqFastTypeQBHeldPush0.step _ _ H R K) as [_ W].
 pose proof ExMulReady.table0 as (_&_&_&C&_).
 pose proof (Capture.capture _ _ _ Q P _ _ _ C) as F.
 change (word (fst(s(S j))) 236944=word (fst(s j)) 324379) in F.
 rewrite F,W in M. destruct (flag (fst(s j)) 56683) eqn:A;[|discriminate].

 exact (ExMulAccept.push0 _ _ H ExMulAccept.p0 (or_introl eq_refl) ExMulAccept.valid0 A K).
Qed.
End M0.
Module M2.
Import StqFastTypeQBHeldDrain2 StqFastTypeQBHeldMul2.
Lemma front init env s j :
 DutTrace.legal init env s (S j) -> DutTrace.signal (env j) reset_n_id 1 1 -> (0<j)%nat ->
 flag (fst(s(S j))) 56756=true ->
 flag (fst(s(S j))) 56729=true /\ ExMulInsert.injected (fst(s j)) ExMulInsert.slot20.
Proof.
 intros L N B D.
 pose proof (proj1 (maintained _ _ _ _ L ltac:(lia))) as G.
 destruct (Frame.at_edge _ _ _ _ L) as [e E].
 split.
 { destruct (flag (fst(s(S j))) 56729) eqn:R;[reflexivity|]. rewrite (proj1 (idle _ _ E G R)) in D. discriminate. }
 pose proof (proj2 (clear _ _ E G) D) as M.
 pose proof (DutEdge.previous _ _ _ _ L) as U.
 pose proof (PrfEdge.running _ _ _ _ L N) as T.
 pose proof T as (d&h&H&_&R&Q&P).
 pose proof (proj1 (clear _ _ H (proj1 (maintained _ _ _ _ U B)))) as K.
 destruct (StqFastTypeQBHeldPush2.step _ _ H R K) as [_ W].
 pose proof ExMulReady.table2 as (_&_&_&C&_).
 pose proof (Capture.capture _ _ _ Q P _ _ _ C) as F.
 change (word (fst(s(S j))) 236957=word (fst(s j)) 324039) in F.
 rewrite F,W in M. destruct (flag (fst(s j)) 56765) eqn:A;[|discriminate].

 exact (ExMulAccept.push0 _ _ H ExMulAccept.p2 (or_intror eq_refl) ExMulAccept.valid2 A K).
Qed.
End M2.
End PipelineProductFront.
