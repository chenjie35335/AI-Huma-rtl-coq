From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutCsrPathFreeFire.

From Huma Require Import HumaDutCsrPathIqOrdered HumaDutCsrPathIqVersionWriter
 HumaDutCsrPathIqSampled HumaDutStqFastTypeQBOrder HumaDutStqFastTypeQPlain
 HumaDutStqFastTypeQBUnited HumaDutNpcDeepTagUnited.

From Huma Require Import HumaDutCsrPathIqOnceRank HumaDutCsrPathFreeFire HumaDutRobDoneHistory.
From Huma Require Import HumaDutCsrPathIqRingFire.
From Huma Require Import HumaDutCsrPathIqRingSlot HumaDutCsrPathIqRingAcross
 HumaDutStqFastTypeQBNoKill HumaDutCsrPathIqRollGap.
From Huma Require Import HumaDutCsrPathIqRingRoll.
From Huma Require Import HumaDutCsrPathIqRingEnd HumaDutCsrPathIqLiveOrder HumaDutCsrPathIqCheckpoint
 HumaDutStateNextRetiredTag HumaDutExDivTrace HumaDutEdge.
From Huma Require Import HumaDutCsrPathIqRingFinish HumaDutCsrPathIqLiveHidden HumaDutCsrPathIqLiveResident HumaDutStateNextLocal
 HumaDutCsrPathIqOncePool HumaDutCsrPathIqOnceGate HumaDutStateNextWindow HumaDutStateNextExclusive
 HumaDutCsrPathIqFillClosure HumaDutCsrPathIqPtrFinish HumaDutCsrPathIqFillVacated.
From Huma Require Import HumaDutCsrPathIqLiveFinish HumaDutCsrPathIqAfterOrder HumaDutCsrPathFreeClaim
 HumaDutStateNextSource HumaDutStateNextInput HumaDutStateNextPoolHistory HumaDutStateNextFree HumaDutWbRobNonzero.
Module CsrPathIqAfterLast.
Import WbRobRetained CsrPathIqOnceRank StateNextWindow.
Definition live env s j n :=
 let v:=recorded_tag (fst(s j)) n in
 forall t m p h u, WbRobNonzero.allocated_lane s j n t m ->
 StateNextSource.selected env s m t p -> StateNextInput.elim (fst(s p)) m=false ->
 StateNextFree.grant (fst(s p)) m v h ->
 let a:=address (fst(s p)) h in StateNextPoolHistory.last env s a v p u ->
 CsrPathIqOnceGate.unspent env s j 8 a u.
Theorem fresh init env s j n:
 DutTrace.legal init env s (S j) -> DutTrace.signal (env j) reset_n_id 1 1 ->
 DutTrace.signal (env (S j)) reset_n_id 1 1 ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 StateNextLocal.reserved (fst(s j)) n -> live env s j n.
Proof.
 intros L0 R0 U0 N P Res. pose proof (DutEdge.previous _ _ _ _ L0) as L.
 unfold live. intros t b y r q T Sel No G Y. unfold CsrPathIqOnceGate.unspent.
 set (a:=address (fst(s y)) r) in *.
 intros u h U H Before Ru E Bad.
 destruct Before as [O|[-> O]].
 { exact (CsrPathIqLiveFinish.live _ _ _ _ _ L N P Res t b y r q T Sel No G Y u h U H (or_introl O) Ru E Bad). }
 destruct Bad as (p&D&Last).
 pose proof (proj1 (NpcDeepTagUnited.maintained _ _ _ _ L N P)) as Dr.
 assert (C:claim env s j h p a) by (eexists;exact D).
 destruct (granted _ _ _ _ _ _ _ L U H E C) as (A&B&l&z&M&K&W&Q&F).
 destruct G as (R&V&Pick&_).
 pose proof (proj1 (proj1 T)) as Z. pose proof (proj1 Sel) as Pos.
 destruct (CsrPathIqAfterOrder.prior _ _ _ _ _ _ _ _ _ _ _ L0 R0 U0 Dr Res T Sel A E W)
   as [Time|[Time Slot]].
 - pose proof (CsrPathIqLiveHidden.all init env s j L N P j h p l a A W C
     ltac:(intros x B0;lia) ltac:(lia) y ltac:(lia)
     ltac:(intros x X;apply (proj2 (proj2 Y));pose proof (proj1 Last);lia)) as Hidden.
   exact (CsrPathIqRingSlot.visible _ a r eq_refl (proj1 V) Hidden).
 - subst p. destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ y L ltac:(lia))) as [d Obs].
   assert (z=r).
   { unfold a,address in F.
     pose proof (Z.div_mod (head (fst(s y))+Z.of_nat z) 128 ltac:(lia)).
     pose proof (Z.div_mod (head (fst(s y))+Z.of_nat r) 128 ltac:(lia)). lia. }
   subst z. apply andb_prop in Q as [Q _].
   pose proof (StateNextExclusive.same_rank _ _ Obs _ _ _ K M (proj1 (proj1 (proj2 T))) Q Pick). lia.
Qed.
End CsrPathIqAfterLast.
