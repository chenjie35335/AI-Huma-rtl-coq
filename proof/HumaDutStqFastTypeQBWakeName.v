From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import LoadLogic ReadZero.

From Huma Require Import HumaDutMatchPath.

From Huma Require Import HumaDutMatchPath.

From Huma Require Import HumaDutStqFastTypeQBPayload.
From Huma Require Import HumaDutStqDataVersion.

From Huma Require Import HumaDutStqDataVersion.
From Huma Require Import HumaDutStqFastTypeQBDVersion HumaDutStqFastTypeQBDLookup
 HumaDutStqFastTypeQBDMux HumaDutStqFastTypeQBDSample.

From Huma Require Import HumaDutStqFastTypeQBDDecoded HumaDutStqFastTypeQPlain HumaDutMatchReplay
 HumaDutStqFastTypeQBDTag HumaDutPriority.

From Huma Require Import HumaDutPipelineVersion HumaDutPipelineSource.
Module StqFastTypeQBWakeName.
Import StqFastTypeQBPayload StqDataVersion StqFastTypeQBDVersion StqFastTypeQBDSample.
Lemma name init env s j i a b x : DutTrace.legal init env s j ->
 Priority.event (env j) (env(S j)) (fst(s j)) i -> (i<8)%nat ->
 StqFastTypeQPlain.no_atomic s j -> span env s j i a b ->
 MatchReplay.dispatched s j i=x ->
 StqFastTypeQBDTag.tag s a b=snd (rs2 (fst(s j)) j i x).
Proof.
 intros L Event I N B D0.
 destruct (StqFastTypeQBDSample.replay _ _ _ _ _ _ _ L B) as (r&h&R&W&E).
 pose proof (StqFastTypeQBDDecoded.decoded _ _ _ _ _ _ _ _ _ L I N B W) as Z.
 rewrite D0 in Z. destruct Z as [D F]. pose proof B as B0.
 destruct B as [[_ [_ [A _]]] [J _]]. pose proof (proj1 W) as P.
 pose proof (MatchPath.earlier _ _ _ _ a L ltac:(lia)) as C.
 pose proof (bitSlice_bounds 20 25 x) as T. change (0<=bitSlice x 20 25<32) in T.
 change (StqFastTypeQBDLookup.rd (fst(s h)) b=bitSlice x 20 25) in D.
 assert (V:0<=StqFastTypeQBDLookup.rd (fst(s h)) b<33) by (rewrite D;lia).
 rewrite E,(StqFastTypeQBDVersion.version _ _ _ _ _ _ _ C A W V),D.
 unfold rs2. destruct (bitSlice x 20 25=?0) eqn:Z.
 - apply Z.eqb_eq in Z. rewrite Z,(zero _ _ _ h b (MatchPath.earlier _ _ _ _ h L ltac:(lia)) ltac:(lia) (proj1 A)).
   destruct (flag _ _);reflexivity.
 - apply Z.eqb_neq in Z. specialize (F Z).
   change (flag (fst(s h)) (ReadZero.id (StqFastTypeQBDMux.floating b))=false) in F. rewrite F.
   exact (PipelineVersion.read init env s j i (bitSlice x 20 25) h b L Event I N ltac:(lia)
     (PipelineSource.sampled _ _ _ _ _ _ _ _ _ L I B0 (conj R W))).
Qed.
End StqFastTypeQBWakeName.
