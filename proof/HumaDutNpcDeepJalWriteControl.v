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
From Huma Require Import HumaDutMatchPort HumaDutPclenBank HumaDutNpc HumaDutMatchFtqRead HumaDutStq.
Import MatchPort PclenBank MatchFtqRead.
From Huma Require Import HumaDutPclenRead HumaDutStqUpdate HumaDutMatchFtqLatch.
From Huma Require Import HumaDutMatchFtqLogic HumaDutMatchFtqMask HumaDutLoadAddress HumaDutPclenLatch.
Import LoadLogic MatchFtqBus.
From Huma Require Import HumaDutMatchFtqEdge HumaDutPclenMask HumaDutPclenBus.
Import MatchFtqMask MatchFtqEdge PclenRead PclenLatch PclenBus.
From Huma Require Import HumaDutNpcDeepJalDirection HumaDutNpcDeepJalTarget.

From Huma Require Import HumaDutNpcDeepMask HumaDutNpcDeepBus HumaDutNpcDeepStages HumaDutNpcDeepArray
 HumaDutNpcDeepStable HumaDutFtqPcBank HumaDutNpcDeepJalWriteEdge.

From Huma Require Import HumaDutNpcDeepJalWriteBus HumaDutNpcDeepJalWriteLatch HumaDutNpcDeepJalWritePc
 HumaDutNpcDeepJalWritePcMask HumaDutNpcDeepJalRead HumaDutMatchFtqOrigin HumaDutWbRobRetained.

From Huma Require Import HumaDutNpcDeepJalWriteHistory HumaDutNpcDeepJalFront HumaDutNpcDeepJalControl
 HumaDutNpcDeepJalPath HumaDutNpcDeepPickAssignment HumaDutRobDoneExecute HumaDutRobDoneEnqueue
 HumaDutGprOriginMatch HumaDutMatchExtract HumaDutNpcNextDirect HumaDutStqFastTypeQBCpControl
 HumaDutStqFastTypeQBCpFlush HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBUnited.

Module NpcDeepJalWriteControl.
Import NpcDeepJalWritePc NpcDeepJalWriteHistory NpcDeepJalPath.
Definition predicted st a x :=
 taken st a=true /\ word st 173600=(input_pc st a+NpcNextDirect.offset_j x) mod 2^32.
Definition aligned (s:nat->IFF) k z :=
 let q:=MatchExtract.cut z 118 6 in let a:=MatchExtract.cut z 115 3 in
 exists h,MatchFtqOrigin.last_write s k q h /\ predicted (fst(s h)) a (GprOriginMatch.insn z).
Definition fetch (s:nat->IFF) j :=
 forall k l t m,(S(S k)<j)%nat -> flag (fst(s k)) (RobExecute.issued l)=true ->
 RobEnqueue.active (fst(s(S t))) m -> NpcDeepPickAssignment.path s t m k l ->
 GprOriginMatch.insn (packet s t m) mod 128=111 -> aligned s k (packet s t m).
Lemma recover init env s k z : DutTrace.legal init env s k ->
 aligned s k z -> NpcDeepJalFront.correct (fst(s k)) z.
Proof.
 intros L [h [W [D E]]].
 pose proof (bitSlice_bounds 118 124 z) as Q. pose proof (bitSlice_bounds 115 118 z) as A.
 destruct (latest init env s k (MatchExtract.cut z 118 6) (MatchExtract.cut z 115 3) h L Q A W)
  as (B&T&P).
 unfold NpcDeepJalFront.correct. rewrite B,T,P,Z.add_mod_idemp_l by lia. exact (conj D E).
Qed.
Definition local env s j:=fetch s j /\ StqFastTypeQBCpControl.unresolved env s j /\ StqFastTypeQBCpFlush.clean env s j.
Theorem reduce init env s j : DutTrace.legal init env s j ->
 local env s j -> NpcDeepJalControl.local env s j.
Proof.
 intros L [B U]. split;[|exact U].
 intros k l t m K I V Y C. exact (recover init env s k _
   (WbRobRetained.prefix _ _ _ _ k L ltac:(lia)) (B k l t m K I V Y C)).
Qed.
Theorem pending init env s j : DutTrace.legal init env s j ->
 StqFastTypeQPlain.no_atomic s j -> local env s j -> StqFastTypeQBUnited.pending env s j.
Proof.
 intros L N B. exact (NpcDeepJalControl.pending _ _ _ _ L N (reduce _ _ _ _ L B)).
Qed.
End NpcDeepJalWriteControl.
