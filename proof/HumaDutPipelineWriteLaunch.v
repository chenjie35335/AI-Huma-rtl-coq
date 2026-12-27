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
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutArbBus.
From Huma Require Import HumaDutNpcDeepLdIqLsuHasData HumaDutNpcDeepLdIqLsuPort HumaDutExMulCapture HumaDutCapture.
From Huma Require Import HumaDutPipelineWriteIndex HumaDutPipelineWriteDuplicate
 HumaDutMatchDecodeBus HumaDutStqFastTypeQBHeldFeedback HumaDutRobFlags.
From Huma Require Import HumaDutPipelineWriteL3 HumaDutPipelineWriteMux HumaDutPipelineWriteRows.
Module PipelineWriteLaunch.
Import PipelineWriteL3 StqFastTypeQBHeldFeedback.
Lemma valid:ArbBus.valid bus.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma active init env s j i :
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 PipelineWriteDuplicate.direct (fst(s(S j))) i ->
 flag (fst(s j)) (id (m (path i)))=true.
Proof.
 intros M I X. unfold PipelineWriteDuplicate.direct in X.
 destruct (verify i I) as (Y&A&B&C&E&_). rewrite <-Y in X.
 destruct (Frame.at_edge _ _ _ _ M) as [b H].
 rewrite (ReadRoute.bit_value _ _ _ _ (logical b _ H _ _ _ _ _ C (RobFlags.bit_at _ _ H _ A) (tap_bit _ _ H _ _ _ B))) in X.
 pose proof (proj1 (andb_prop _ _ X)) as P. clear X.
 destruct (DutEdge.at_edge _ _ _ _ M) as [d [D U]].
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ M)) as [a [J R]].
 assert (K:Capture.ff 4 (ExMulCapture.direct (ReadZero.L 245617 855 766) 4) (ExMulCapture.direct (ReadZero.L 282911 584 841) 4))
   by (vm_compute;repeat constructor;discriminate).
 pose proof (Capture.capture _ _ _ D U _ _ _ K) as Z.
 change (word (fst(s(S j))) 245617=word (fst(s j)) 282911) in Z.
 pose proof (ArbBus.driven _ _ bus 282911 584 841 _ J R valid ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as W.
 cbn [pick mark t key offset id] in P. rewrite Z,W in P.
 destruct (MatchDecodeBus.powered (env j)) eqn:T.
 - pose proof (ArbBus.slice a _ bus (Z.of_nat i-14) 1 _ J valid ltac:(lia) ltac:(lia)
       ltac:(change (Z.of_nat i-14+1<=4);lia) E) as G.
   unfold StqWrite.cut in G. rewrite G in P. exact P.
 - rewrite bitSlice_alt in P by lia. unfold bitSlice' in P.
   rewrite Z.div_0_l,Z.mod_0_l in P by (apply Z.pow_nonzero;lia). discriminate.
Qed.
Definition wbd st q i:=
 flag st (NpcDeepLdIqLsuHasData.selected i)=true /\ word st (PipelineWriteIndex.index i)=q /\
 flag st (PipelineWriteRows.bank false q)=true.
Definition dcl st q i:=
 flag st (NpcDeepLdIqLsuHasData.selected i)=false /\ PipelineWriteIndex.response st i=q /\
 flag st (PipelineWriteRows.bank true q)=true /\ flag st (id (k (path i)))=true /\ flag st (id (r (path i)))=true.
Lemma launch init env s j i q :
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 PipelineWriteDuplicate.direct (fst(s(S j))) i ->
 word (fst(s(S j))) (NpcDeepLdIqLsuPort.bank_id i)=q ->
 wbd (fst(s j)) q i \/ dcl (fst(s j)) q i.
Proof.
 intros M I E X. pose proof (active _ _ _ _ _ M I E) as T.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ M)) as [b H].
 rewrite (PipelineWriteIndex.next _ _ _ _ _ M I) in X.
 destruct (flag (fst(s j)) (NpcDeepLdIqLsuHasData.selected i)) eqn:Z;subst q.
 - left. exact (conj Z (conj eq_refl (PipelineWriteMux.selected _ _ _ H I Z))).
 - right. destruct (verify _ I) as (_&_&_&_&_&O&V&D&P&A&R&J&B&K).
   destruct (split_or _ _ H _ _ _ O V (width_of _ _ _ D) T) as [F|F].
   { change (flag (fst(s j)) (NpcDeepLdIqLsuHasData.selected i)=true) in F. congruence. }
   pose proof (proj1 (high _ _ H _ _ _ D (width_of _ _ _ A) P F)) as G.
   destruct (high _ _ H _ _ _ A (width_of _ _ _ J) R G) as [G0 G1].
   destruct (high _ _ H _ _ _ J K B G0) as [G2 G3].
   exact (conj Z (conj eq_refl (conj (PipelineWriteMux.response _ _ i H I G3) (conj G2 G1)))).
Qed.
End PipelineWriteLaunch.
