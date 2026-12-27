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
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWalkNextIqArray.
Import MatchFtqBus WalkIq.
From Huma Require Import HumaDutWalkNextIqMask HumaDutStqPack.
From Huma Require Import HumaDutWalkNextIqRead HumaDutArbBus HumaDutLoadCore HumaDutStqWrite HumaDutWalkNextIqFlat.
Import ArbBus LoadLogic.
From Huma Require Import HumaDutNpcDeepJalIqFields HumaDutNpcDeepFormats HumaDutNpcNextDirect HumaDutStatusBits HumaDutNpcNextField
 HumaDutArb HumaDutArbGate HumaDutNpcDeepIqBranch HumaDutNpc HumaDutCsrIrq HumaDutExMulMask.
Import ReadZero NpcDeepJalIqFields.
From Huma Require Import HumaDutNpcDeepJalIqPins HumaDutWbRobMask.
Import NpcDeepJalIqPins.
From Huma Require Import HumaDutNpcDeepJalIqCircuit.
Import NpcDeepJalIqCircuit.
From Huma Require Import HumaDutNpcDeepJalIqOffset HumaDutNpcDeepJalIqOrigin
 HumaDutNpcDeepJalIqTrace HumaDutNpcDeepJalIqGroup HumaDutMatchFront HumaDutWalkNextIqOrigin HumaDutWbRobRetained
 HumaDutNpcDeepJalPdControl HumaDutNpcDeepJalPdKind HumaDutNpcDeepJalPdVote HumaDutNpcDeepJalPdTarget HumaDutNpcDeepJalPdFirst
 HumaDutNpcDeepJalFifoBase HumaDutNpcDeepJalPath HumaDutNpcDeepJalFront HumaDutNpcDeepPickAssignment HumaDutRobDoneExecute
 HumaDutRobDoneEnqueue HumaDutGprOriginMatch HumaDutMatchExtract HumaDutMatchSource HumaDutStq HumaDutMatchDecodeBus.
Import MatchFront NpcDeepJalIqOrigin.
From Huma Require Import HumaDutNpcDeepJalIqClass HumaDutNpcDeepJalPdVector HumaDutReadRoute
 HumaDutNpcNextCond HumaDutRobDoneGrant HumaDutReclaim.
From Huma Require Import HumaDutNpcDeepJalFifoMux HumaDutNpcDeepJalFifoTrace HumaDutNpcDeepJalFifoBits HumaDutNpcDeepJalFifoEdge
 HumaDutPclenFifoRead HumaDutMatchHold HumaDutPclenFifoBus HumaDutPclenFifoData HumaDutFrontValidPins.
From Huma Require Import HumaDutNpcDeepJalIqStop HumaDutNpcDeepJalIqKeep.
Import NpcDeepJalIqStop NpcDeepJalIqKeep.
From Huma Require Import HumaDutNpcDeepJalIqHeld HumaDutNpcDeepJalIqInstr HumaDutMatchFtqEdge HumaDutMatchFtqMask.
From Huma Require Import HumaDutNpcDeepJalIbFire HumaDutMatchPipe HumaDutMatchLatch HumaDutMatchPipeEdge.
Import ExMulMask.
From Huma Require Import HumaDutNpcDeepJalIbEntry HumaDutRobFlags HumaDutWbRobReflect.
Import NpcDeepJalIbFire NpcDeepJalIbEntry WbRobReflect.
From Huma Require Import HumaDutNpcDeepJalIbMux.
Import NpcDeepJalIbMux.
From Huma Require Import HumaDutNpcDeepJalIbTable HumaDutNpcDeepJalIbSelected HumaDutNpcDeepJalIbArray HumaDutNpcDeepJalIbRead.
Import NpcDeepJalIbTable NpcDeepJalIbSelected.
From Huma Require Import HumaDutNpcDeepJalIbLayout HumaDutNpcDeepJalIbBank.
Import NpcDeepJalIbLayout NpcDeepJalIbBank.
Module NpcDeepJalIbEdge.
Definition writes st i:=flag st (id (enable i)).
Definition regval st i a w:=StqWrite.cut (word st (base i+a)) 0 w.
Definition row st i:=(regval st i 3 32,regval st i 0 6,regval st i 2 3).
Lemma hold st i:MatchPipe.projection (ExMulMask.data st (stored i)) 11 4=row st i.
Proof.
 unfold stored,tap_at,MatchPipe.projection,MatchExtract.cut,row,regval.
 cbn [ExMulMask.data width pick offset key].
 repeat (rewrite StqWrite.cut_split by lia; repeat match goal with |- context [if ?x then _ else _] => let v:=eval vm_compute in x in change x with v; cbn iota end).
 reflexivity.
Qed.
Lemma fetched st q : 0<=q<64 ->
 MatchPipe.projection (NpcDeepJalIbArray.item st q) 11 4=row st (Z.to_nat q).
Proof.
 intro Q. pose proof (NpcDeepJalIbArray.fields _ Q) as F.
 unfold NpcDeepJalIbArray.layout in F. rewrite !andb_true_iff in F. destruct F as [[A B] C].
 unfold MatchPipe.projection,MatchExtract.cut,row,regval,base.
 rewrite Z2Nat.id by lia. repeat rewrite StqWrite.cut_zero by lia.
 exact (f_equal2 (@Datatypes.pair _ _) (f_equal2 (@Datatypes.pair _ _)
   (NpcDeepJalIbArray.field_value st q 11 3 32 32 Q A ltac:(lia) ltac:(lia))
   (NpcDeepJalIbArray.field_value st q 4 0 6 6 Q B ltac:(lia) ltac:(lia)))
   (NpcDeepJalIbArray.field_value st q 1 2 3 3 Q C ltac:(lia) ltac:(lia))).
Qed.
Theorem step init env s j i: DutTrace.legal init env s (S j) -> (i<64)%nat ->
 row (cycle s (S j)) i=if writes (cycle s j) i then
 MatchPipe.projection (word (cycle s j) (port i)) 11 4 else row (cycle s j) i.
Proof.
 intros L I. destruct (connected _ I) as (D&E&A&V&X&Y&Z).
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 assert (C:forall a w o,wired i a w o -> regval (cycle s (S j)) i a w=
   StqWrite.cut (word (cycle s j) (id (latch i))) o w).
 { intros a w o K. exact (MatchPipeEdge.capture _ _ _ _ _ _ _ _ _ _ _ _ H U K ltac:(lia)). }
 unfold row at 1. rewrite (C _ _ _ X),(C _ _ _ Y),(C _ _ _ Z).
 change (MatchPipe.projection (word (cycle s j) (id (latch i))) 11 4=if writes (cycle s j) i then MatchPipe.projection (word (cycle s j) (port i)) 11 4 else row (cycle s j) i).
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [e P].
 pose proof (MatchFtqBus.same _ _ _ _ _ (mux _ _ P _ _ _ _ _ _ _ _ _ _ D ltac:(lia)
   (tap_bit e (cycle s j) P _ _ _ E) (PhysicalPc.get _ _ P _ _ _ _ A)
   (ExMulMask.payload _ _ P _ V))) as M.
 unfold writes,cycle. rewrite M. destruct (flag _ _);[reflexivity|apply hold].
Qed.
End NpcDeepJalIbEdge.
