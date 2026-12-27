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
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutNpcBankCheck HumaDutResultCheck HumaDutResult HumaDutReclaim HumaDutReadRoute
 HumaDutTrace.

From Huma Require Import HumaDutStqWrite HumaDutPtwNextDWrite.

From Huma Require Import HumaDutNpcDeepStaTlbWrite HumaDutStq.

From Huma Require Import HumaDutNpcDeepStaTlbRows HumaDutNpcDeepStaTlbMemory HumaDutNpcDeepStaTlbSource HumaDutNpcDeepStaTlbResident HumaDutNpcDeepLoadTlbResident HumaDutSelect HumaDutStore HumaNative.
From Huma Require Import HumaDutPack HumaDutGuard HumaDutPipelineDataCompare HumaDutPipelineDataForm HumaDutWalkNextBarePhase HumaDutPtwNext HumaDutPc.
From Huma Require Import HumaDutPipelineDataMatch.
From Huma Require Import HumaDutNpcDeepLoadTlbOne HumaDutNpcDeepLoadTlbCache
 HumaDutNpcDeepStaTlbBitmap HumaDutNpcDeepStaTlbHistory HumaDutNpcDeepStaTlbMode
 HumaDutNpcDeepLoadTlbPort HumaDutNpcDeepLoadTlbChannel HumaDutNpcDeepLoadTlbLane
 HumaDutNpcDeepLoadTlbSv32 HumaDutPtwNextDport HumaDutPtwNextAligned.
From Huma Require Import HumaDutNpcDeepStaTlbOne HumaDutNpcDeepStaTlbCache
 HumaDutNpcDeepStaTlbBitmap HumaDutNpcDeepStaTlbHistory HumaDutNpcDeepStaTlbMode
 HumaDutNpcDeepStaTlbPort HumaDutNpcDeepStaTlbChannel HumaDutNpcDeepStaTlbLane
 HumaDutNpcDeepStaTlbSv32 HumaDutPtwNextDport HumaDutPtwNextAligned.
Module PipelineDataRequest.
Module Load.
Import NpcDeepLoadTlbOne NpcBankCheck NpcDeepLoadTlbResident.
Lemma current d st i q:observed d st -> (i<4)%nat -> 0<=q<64 ->
 chosen st i q=true -> flag st (id(request i q))=true.
Proof.
 intros H I Q C.
 pose proof (proj1 (forallb_forall _ _) all i (proj2 (in_seq 4 0 i) ltac:(lia))) as A.
 pose proof (proj1 (forallb_forall _ _) A (Z.to_nat q) (proj2 (in_seq 64 0 (Z.to_nat q)) ltac:(lia))) as B.
 unfold test in B. rewrite Z2Nat.id in B by lia. destruct (checked_at _ _ _ B) as [B0 [l [F R]]].
 pose proof (proj1 (forallb_forall _ _) NpcDeepLoadTlbOne.checked i (proj2 (in_seq 4 0 i) ltac:(lia))) as G.
 unfold NpcDeepLoadTlbOne.check in G. rewrite !andb_true_iff,Z.eqb_eq in G. destruct G as [[[[G W] _] _] _].
 change ((bitSlice (word st (id(out i))) q (q+1)=?1)=true) in C.
 rewrite Reclaim.extract,(data _ _ _ H I),Z.land_spec in C by lia. apply andb_prop in C as [C _].
 pose proof (ArbBus.slice d st (bits i) q 1 _ H (bus_ok _ _ G) ltac:(lia) ltac:(lia) ltac:(lia) B0) as J.
 rewrite <-Reclaim.extract in C by lia. unfold StqWrite.cut in J. rewrite J in C.
 exact C.
Qed.
End Load.
Module Sta.
Import NpcDeepStaTlbOne NpcBankCheck NpcDeepStaTlbResident.
Lemma current d st i q:observed d st -> (i<3)%nat -> 0<=q<64 ->
 chosen st i q=true -> flag st (id(request i q))=true.
Proof.
 intros H I Q C.
 pose proof (proj1 (forallb_forall _ _) all i (proj2 (in_seq 3 0 i) ltac:(lia))) as A.
 pose proof (proj1 (forallb_forall _ _) A (Z.to_nat q) (proj2 (in_seq 64 0 (Z.to_nat q)) ltac:(lia))) as B.
 unfold test in B. rewrite Z2Nat.id in B by lia. destruct (checked_at _ _ _ B) as [B0 [l [F R]]].
 pose proof (proj1 (forallb_forall _ _) NpcDeepStaTlbOne.checked i (proj2 (in_seq 3 0 i) ltac:(lia))) as G.
 unfold NpcDeepStaTlbOne.check in G. rewrite !andb_true_iff,Z.eqb_eq in G. destruct G as [[[[G W] _] _] _].
 change ((bitSlice (word st (id(out i))) q (q+1)=?1)=true) in C.
 rewrite Reclaim.extract,(data _ _ _ H I),Z.land_spec in C by lia. apply andb_prop in C as [C _].
 pose proof (ArbBus.slice d st (bits i) q 1 _ H (bus_ok _ _ G) ltac:(lia) ltac:(lia) ltac:(lia) B0) as J.
 rewrite <-Reclaim.extract in C by lia. unfold StqWrite.cut in J. rewrite J in C.
 exact C.
Qed.
End Sta.
End PipelineDataRequest.
