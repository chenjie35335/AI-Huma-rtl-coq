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
Module CsrPathIqLiveFinish.
Import WbRobRetained CsrPathIqOnceRank StateNextWindow.
Theorem live init env s j n:
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 StateNextLocal.reserved (fst(s j)) n -> CsrPathIqOncePool.live env s j n.
Proof.
 intros L N P Res. unfold CsrPathIqOncePool.live. intros t b y r q T Sel No G Y. unfold CsrPathIqOnceGate.unspent. set (a:=address (fst(s y)) r) in *. intros u h U H Before Ru E (p&D&Last).
 assert (O:(u<j)%nat) by (unfold CsrPathIqOnceGate.before in Before;lia).
 pose proof (prefix _ _ _ _ u L ltac:(lia)) as Lu.
 pose proof (proj1 (NpcDeepTagUnited.maintained _ _ _ _ L N P)) as Dr.
 assert (C:claim env s u h p a) by (eexists;exact D).
 destruct (granted _ _ _ _ _ _ _ Lu U H E C) as (A&B&l&z&M&K&W&Q&F).
 destruct G as (R&V&Pick&_).
 pose proof (proj1 (proj1 T)) as Z. pose proof (proj1 Sel) as Pos.
 destruct (CsrPathIqLiveResident.prior _ _ _ _ _ _ _ _ _ _ _ _ L Dr Res T Sel A W O)
   as [Time|[Time Slot]].
 - assert (Flush:CsrPathIqRingFinish.flushed env s j).
   { apply (CsrPathIqFillClosure.flushed_at _ _ _ _ L N P). intros k i x c I J R0 E0 C0 w X S0 F0.
     exact (CsrPathIqPtrFinish.align _ _ _ _ L N P k i x c I J R0 E0 C0). }
   pose proof (CsrPathIqLiveHidden.all init env s j L N P u h p l a A W C
     (Flush u h p a ltac:(lia) H Ru E C) ltac:(lia) y ltac:(lia)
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
End CsrPathIqLiveFinish.
