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
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutTrace HumaDutEdge.

Import HumaNative.

From Huma Require Import HumaDutStqStaMode HumaDutWalkNext.

From Huma Require Import HumaDutNpcDeepLoadTlbRecord HumaDutNpcDeepLoadTlbChannel
 HumaDutPtwNextDrobCheck HumaDutPtwNextDrobStep HumaDutPtwNextDrobHistory HumaDutPtwNextDrobRead
 HumaDutPtwNextDrob HumaDutPtwNextDport HumaDutPipelineSv32Load HumaDutStqStaMode HumaDutCapture
 HumaDutMatchFtqLogic.

From Huma Require Import HumaDutNpcDeepStaTlbLast.
Module NpcDeepLoadTlbLast.
Import NpcDeepStaTlbLast.
Lemma forced init env s j i:DutTrace.legal init env s j -> (i<8)%nat ->
 PipelineSv32Load.permit (fst(s j)) i=true -> StqStaMode.direct (fst(s j))=false ->
 PtwDrobRead.same (fst(s j)) i=true /\ word (fst(s j)) (PtwDrobRead.bank (PtwDrob.robno (fst(s j)) i))<>0.
Proof.
 intros L I P M. unfold PipelineSv32Load.permit in P. rewrite M in P.
 assert (X:WalkNext.data (fst(s j)) i<>0).
 { intro T. rewrite T in P. change (false=true) in P. discriminate P. }
 assert (A:PtwDrobRead.same (fst(s j)) i=true).
 { destruct (PtwDrobRead.same _ _) eqn:Y;[reflexivity|].
   destruct (Frame.at_edge _ _ _ _ L) as [d H].
   destruct (PtwDrobRead.routing _ I) as (G & D & _ & R).
   pose proof (tap_bit _ _ H _ _ _ G) as T. unfold PtwDrobRead.same in Y. rewrite Y in T.
   exfalso. apply X. exact (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux _ _ H _ _ _ _ _ _ _ false _ 0 R
     ltac:(lia) T (PhysicalPc.get _ _ H _ _ _ _ D) ltac:(split;[lia|reflexivity]))). }
 split;[exact A|]. rewrite <- (PtwDrobRead.delivered _ _ _ _ _ L I A). exact X.
Qed.
Theorem latest init env s j i k n:DutTrace.legal init env s j -> (i<8)%nat -> (k<j)%nat ->
 PipelineSv32Load.permit (fst(s j)) i=true -> StqStaMode.direct (fst(s j))=false ->
 last s j (PtwDrob.robno (fst(s j)) i) k (id (PtwDport.result (NpcDeepLoadTlbChannel.channel n))) ->
 NpcDeepLoadTlbRecord.origin s j i k n.
Proof.
 intros L I K P M D. destruct (forced _ _ _ _ _ L I P M) as (A&B).
 split;[exact A|]. exact (recover _ _ _ _ _ _ _ L (proj1 (PtwDrob.on_trace _ _ _ _ _ L I)) K B D).
Qed.
End NpcDeepLoadTlbLast.

