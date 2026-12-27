From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutMatchFtqLogic HumaDutEdge HumaDutTrace.

From Huma Require Import HumaDutNpcDeepStaTlbMemory HumaDutCapture HumaDutPtwNextDWrite HumaNative.

From Huma Require Import HumaDutNpcDeepStaTlbWrite HumaDutRetire HumaDutInput HumaDutStq.

From Huma Require Import HumaDutNpcDeepStaTlbBitmap HumaDutPtwNextDLayout HumaDutPtwNextAligned.
From Huma Require Import HumaDutNpcDeepStaTlbHistory HumaDutPipelineDataForm HumaDutPipelineDataChain HumaDutPipelineDataHeight HumaDutPtwNextDPaths HumaDutPtwNextDChoice HumaDutPtwNext HumaDutReadRoute HumaDutStqWrite.
From Huma Require Import HumaDutNpcDeepStaTlbForm HumaDutNpcDeepStaTlbRows HumaDutPipelineDataPermChain HumaDutNpcDeepStaTlbFill HumaDutPtwNextValid.
Module PipelineDataPermHistory.
Import NpcDeepStaTlbBitmap NpcDeepStaTlbWrite.
Definition perms st q:=word st (NpcDeepStaTlbRows.tag q+1).
Theorem sync init env s j q t:DutTrace.legal init env s j ->
 0<=q<64 -> present (fst(s j)) q=true -> PtwDWrite.last_write s j q t ->
 perms (fst(s j)) q=word (fst(s t)) 271555.
Proof.
 induction j as [|j IH];intros L Q V [J [X Y]];[lia|].
 destruct (NpcDeepStaTlbHistory.prior _ _ _ _ _ L Q V) as [R B].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (NpcDeepStaTlbWrite.sync _ _ _ _ q P R) as E.
 unfold perms. rewrite (transfer _ _ _ _ q 1 0 8 L Q ltac:(lia) ltac:(lia) ltac:(lia) (proj2 (proj2 (NpcDeepStaTlbForm.cert q Q)))).
 destruct (Nat.eq_dec t j) as [->|D].
 - rewrite <- E in X. rewrite X. apply andb_prop in X as [X _].
   destruct (Stq.on_trace _ _ _ _ P) as [d [H U]].
   exact (PipelineDataPermChain.field _ _ 6%nat H U ltac:(lia)).
 - assert (T:write (fst(s j)) q=false) by (rewrite E;apply Y;lia).
   rewrite T. destruct B as [B|B];[|congruence].
   apply IH;[assumption|assumption|assumption|]. split;[lia|]. split;[exact X|]. intros;apply Y;lia.
Qed.
End PipelineDataPermHistory.

