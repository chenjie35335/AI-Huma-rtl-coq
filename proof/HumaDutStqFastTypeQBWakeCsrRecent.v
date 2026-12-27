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
From Huma Require Import HumaDutPrfEdge HumaDutReadRoute.
Import PrfEdge.

From Huma Require Import HumaDutExAluDispatch0 HumaDutCapture HumaDutExMulReady
 HumaDutStqFastTypeQBHeldFirst HumaDutStqFastTypeQBHeldDrain0 HumaDutStqFastTypeQBHeldCarry0
 HumaDutStqFastTypeQBHeldPush0 HumaDutStqFastTypeQBHeldFeedback.

From Huma Require Import HumaDutStqFastTypeQBHeldStage HumaDutRobDoneGrant.

From Huma Require Import HumaDutStqFastTypeQBHeldUnit0 HumaDutStqFastTypeQBHeldMul0.

Module StqFastTypeQBWakeCsrRecent.
Import StqFastTypeQBHeldStage StqFastTypeQBHeldMul0.
Lemma prior init env s q :
 DutTrace.legal init env s (S q) -> flag (fst(s(S q))) 52738=true ->
 (0<q)%nat /\ flag (fst(s q)) 52741=true.
Proof.
 intros L M. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ L) as [a J].
 destruct StqFastTypeQBHeldUnit0.wired as (U & B & _).
 pose proof (live _ _ _ J U M) as V.
 destruct (StqFastTypeQBHeldFirst.cases _ _ _ _ P) as [X|[K R]].
 { rewrite (StqFastTypeQBHeldStage.reset _ _ _ _ _ L X U) in V. discriminate. }
 split;[exact K|]. pose proof (PrfEdge.running _ _ _ _ L R) as T.
 pose proof T as (d&b&H&_&Z&_).
 pose proof (proj1 (StqFastTypeQBHeldDrain0.clear _ _ H (proj1 (maintained _ _ _ _ P K)))) as D.
 pose proof (proj1 (StqFastTypeQBHeldPush0.step _ _ H Z D)) as Q.
 destruct (flag (fst(s q)) 52741) eqn:F;[reflexivity|].
 pose proof (proj2 (replay _ _ _ _ T U B V F)) as Y.
 pose proof (proj2 (StqFastTypeQBHeldFeedback.high _ _ H (ReadZero.L 52743 378 21) (ReadZero.L 52738 296 92) (ReadZero.L 52742 365 111)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) Y)) as W.
 pose proof (tap_bit _ _ H 56685 360 451 ltac:(vm_compute;auto)) as A. rewrite Q in A.
 change (flag (fst(s q)) 52742=true) in W.
 rewrite (ReadRoute.bit_value _ _ _ _ (RobGrant.logical_not _ _ H 52742 365 111 56685 _ ltac:(vm_compute;reflexivity) A)) in W. discriminate.
Qed.
Lemma both init env s q :
 DutTrace.legal init env s (S q) ->
 flag (fst(s(S q))) 52753=true -> flag (fst(s(S q))) 56672=true ->
 (0<q)%nat /\ flag (fst(s q)) 52738=true /\ flag (fst(s q)) 52756=true.
Proof.
 intros L A M. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ L) as [a J].
 pose proof (proj2 (StqFastTypeQBHeldDrain0.clear _ _ J (proj1 (maintained _ _ _ _ L ltac:(lia)))) M) as Y.
 destruct (StqFastTypeQBHeldFirst.cases _ _ _ _ P) as [X|[K R]].
 { pose proof (StqFastTypeQBHeldFirst.reset _ _ _ _ _ L X ExMulReady.table0) as Z.
   change (word (fst(s(S q))) 236944=0) in Z. congruence. }
 split;[exact K|]. pose proof (PrfEdge.running _ _ _ _ L R) as T.
 pose proof T as (d&b&H&_&Z&B&U).
 pose proof (proj1 (StqFastTypeQBHeldDrain0.clear _ _ H (proj1 (maintained _ _ _ _ P K)))) as D.
 pose proof (proj2 (StqFastTypeQBHeldPush0.step _ _ H Z D)) as Q.
 pose proof ExMulReady.table0 as (_&_&_&C&_).
 pose proof (Capture.capture _ _ _ B U _ _ _ C) as F.
 change (word (fst(s(S q))) 236944=word (fst(s q)) 324379) in F.
 rewrite Y,Q in F. destruct (flag (fst(s q)) 56683) eqn:E;[|discriminate].
 split.
 - exact (proj1 (StqFastTypeQBHeldFeedback.high _ _ H (ReadZero.L 56683 325 113) (ReadZero.L 52738 296 92) (ReadZero.L 56682 322 694)
     ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) E)).
 - destruct (flag (fst(s q)) 52756) eqn:W;[reflexivity|].
   assert (S0:setup ExAluDispatch0.port) by (vm_compute;repeat constructor;discriminate).
   pose proof (proj2 (replay _ _ _ (ReadZero.L 52757 355 258) T S0 ltac:(vm_compute;repeat constructor)
     (live _ _ _ J S0 A) W)) as V.
   destruct (StqFastTypeQBHeldCarry0.held _ _ H V) as [B0 B1].
   rewrite (free _ _ _ _ L R B0 B1) in M. discriminate.
Qed.
End StqFastTypeQBWakeCsrRecent.
