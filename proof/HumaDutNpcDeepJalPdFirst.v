From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutStqPack HumaDutLoadCore.
Import StqPack.
From Huma Require Import HumaDutMatchFtqLogic HumaDutMatchFtqEdge.
Import LoadLogic MatchFtqBus.
From Huma Require Import HumaDutArbBus HumaDutStqWrite.
Import ArbBus.
From Huma Require Import HumaDutPclenFifoData.
Import PclenFifoData.
From Huma Require Import HumaDutPclenFifoRead HumaDutPclenFifoMask.
Import PclenFifoRead PclenFifoMask.
From Huma Require Import HumaDutStq HumaDutNpc HumaDutPclenRead HumaDutPclenFifoBus HumaDutPclenFront HumaDutPclenHold HumaDutMatchFtqRead HumaDutMatchReplay.
Import PclenFifoBus MatchReplay.

From Huma Require Import HumaDutPclenFifoEdge HumaDutMatchFront HumaDutMatchF2B HumaDutMatchF2BEdge
 HumaDutMatchF2BRead HumaDutMatchF2BMask HumaDutMatchHold HumaDutMatchSource HumaDutNpcDeepJalWriteBus
 HumaDutNpcDeepJalWriteHistory HumaDutNpcDeepJalWritePc.

From Huma Require Import HumaDutNpcDeepJalFifoBits HumaDutMatchDecodeBus HumaDutWbRobRetained
 HumaDutNpcDeepJalWriteControl HumaDutNpcNextDirect HumaDutMatchFtqOrigin.

From Huma Require Import HumaDutNpcDeepJalPath HumaDutNpcDeepJalFront HumaDutNpcDeepPickAssignment
 HumaDutRobDoneExecute HumaDutRobDoneEnqueue HumaDutGprOriginMatch HumaDutMatchExtract.

From Huma Require Import HumaDutNpcNextCond HumaDutNpcDeepIqBranch HumaDutCsrIrq HumaDutReadRoute
 HumaDutExMulMask HumaDutArbGate HumaDutStqUpdate HumaDutNpcDeepBackActive.

From Huma Require Import HumaDutNpcDeepJalPdKind HumaDutStqFastTypeQBBlocked HumaDutStateNextOnehot
 HumaDutNpcDeepBackLeast HumaDutPtwNextOneHot HumaDutReclaim.

From Huma Require Import HumaDutNpcDeepJalPdVector.
Module NpcDeepJalPdFirst.
Import NpcDeepJalPdKind NpcDeepJalPdVector.
Definition first st l:=forall i,0<=i<l -> taken st i=false.
Definition chosen st l:=Z.testbit (word st 172987) l.
Lemma least d st l : observed d st -> 0<=l<8 -> first st l -> taken st l=true ->
 forall i,0<=i<8 -> chosen st i=(i=?l).
Proof.
 intros H L F T. pose proof (ArbBus.evaluate d st _ H (checked true)) as G.
 set (x:=bits st true). change (good d st 8 (expr (pack8 true)) x) in G.
 assert (A:Z.testbit x l=true) by exact (eq_trans (at_bit _ _ true _ H L) T).
 assert (B:0<x<2^8).
 { pose proof (proj1 G). assert (x<>0) by (intro E;rewrite E,Z.bits_0 in A;discriminate). lia. }
 destruct (NpcDeepBackLeast.marked x 8%nat B) as (j&J&M).
 rewrite Z.land_spec,Z.mod_pow2_bits_low in M by lia. apply andb_true_iff in M. destruct M as [P Q].
 assert (D:Z.of_nat j=l).
 { destruct (Z.lt_trichotomy (Z.of_nat j) l) as [K|[K|K]];[|exact K|].
   - pose proof (F (Z.of_nat j) ltac:(lia)) as R.
     pose proof (at_bit d st true (Z.of_nat j) H ltac:(lia)) as V. change (Z.testbit x (Z.of_nat j)=taken st (Z.of_nat j)) in V. congruence.
   - pose proof (PtwOneHot.least x l (Z.of_nat j) ltac:(lia) P Q). congruence. }
 rewrite D in Q. intros i I. unfold chosen. rewrite (priority _ _ H),Z.land_spec,Z.mod_pow2_bits_low by lia. fold x.
 destruct (Z.lt_trichotomy i l) as [K|[->|K]].
 - rewrite (PtwOneHot.least x i l ltac:(lia) A Q),(proj2 (Z.eqb_neq i l) ltac:(lia)). reflexivity.
 - now rewrite A,Q,Z.eqb_refl.
 - rewrite (proj2 (Z.eqb_neq i l) ltac:(lia)). destruct (Z.testbit x i) eqn:Y;[|reflexivity].
   destruct (Z.testbit (-x) i) eqn:Z;[|reflexivity].
   pose proof (PtwOneHot.least x l i ltac:(lia) Y Z). congruence.
Qed.
Theorem active d st l : observed d st -> 0<=l<8 -> taken st l=true ->
 flag st (id (relative l))=true -> chosen st l=true ->
 PhysicalGuard.read d st 172988 true /\ PhysicalGuard.read d st 173008 true.
Proof.
 intros H L T R C. split.
 - exact (nonzero d st (expr (pack8 true)) (bits st true) 172988 323 650 l H L ltac:(vm_compute;reflexivity)
    (ArbBus.evaluate _ _ _ H (checked true)) (eq_trans (at_bit _ _ true _ H L) T)).
 - pose proof (PhysicalPc.get d st H 172987 8 332 0 ltac:(vm_compute;auto)) as W.
   pose proof (StateNextOnehot.band d st H (ReadZero.L 173007 338 8) (node 172987) (expr (pack8 false)) _ _
    ltac:(vm_compute;reflexivity) W (ArbBus.evaluate _ _ _ H (checked false))) as E.
   apply (nonzero d st (node 173007) (word st 173007) 173008 342 1 l H L ltac:(vm_compute;reflexivity)
    (PhysicalPc.get d st H 173007 8 338 8 ltac:(vm_compute;auto))).
   change (word st 173007=Z.land (word st 172987) (bits st false)) in E.
   unfold chosen in C. rewrite E,Z.land_spec,C,(at_bit _ _ false _ H L). exact R.
Qed.
End NpcDeepJalPdFirst.
