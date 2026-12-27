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

From Huma Require Import HumaDutNpcDeepJalFifoBits HumaDutNpcDeepJalFifoEdge HumaDutNpcDeepJalFifoMux
 HumaDutMatchDecodeBus HumaDutWbRobRetained HumaDutNpcDeepJalWriteControl HumaDutNpcNextDirect HumaDutMatchFtqOrigin.

From Huma Require Import HumaDutNpcDeepJalFifoLane HumaDutNpcDeepJalFifoTrace HumaDutNpcDeepJalFifoBase
 HumaDutNpcDeepJalPath HumaDutNpcDeepJalFront HumaDutNpcDeepPickAssignment HumaDutRobDoneExecute
 HumaDutRobDoneEnqueue HumaDutGprOriginMatch HumaDutMatchExtract.

Module NpcDeepJalFifoControl.
Import MatchFront NpcDeepJalPath.
Definition corrected st l x :=
 Z.testbit (word st (277467-3*l)) 0=true /\
 word st 277363=(NpcDeepJalFifoBase.fetch st+4*l+NpcNextDirect.offset_j x) mod 2^32.
Definition aligned env (s:nat->IFF) k z :=
 let q:=MatchExtract.cut z 118 6 in let l:=MatchExtract.cut z 115 3 in
 exists u, MatchSource.trace env s k q=Sent u /\ corrected (cycle s u) l (GprOriginMatch.insn z).
Definition fetch env (s:nat->IFF) j :=
 forall k l t m,(S(S k)<j)%nat -> flag (cycle s k) (RobExecute.issued l)=true ->
 RobEnqueue.active (cycle s (S t)) m -> NpcDeepPickAssignment.path s t m k l ->
 GprOriginMatch.insn (packet s t m) mod 128=111 -> aligned env s k (packet s t m).
Lemma latest env s k q u : MatchSource.trace env s k q=Sent u ->
 exists h,MatchFtqOrigin.last_write s k q h /\ allocation env s h=Sent u.
Proof.
 induction k as [|k IH];[discriminate|]. cbn [MatchSource.trace].
 destruct (MatchFtqEdge.writes (cycle s k) q) eqn:F.
 - intro T. exists k. split;[|exact T]. split;[lia|]. split;[exact F|intros;lia].
 - intro T. destruct (IH T) as (h&(H&W&U)&A). exists h. split;[|exact A].
   split;[lia|]. split;[exact W|]. intros m M. destruct (Nat.eq_dec m k);[subst;exact F|apply U;lia].
Qed.
Theorem aligned_write init env s k z : DutTrace.legal init env s k ->
 aligned env s k z -> NpcDeepJalWriteControl.aligned s k z.
Proof.
 intros L (u&T&D&E). destruct (latest _ _ _ _ _ T) as (h&W&P). exists h. split;[exact W|].
 pose proof (WbRobRetained.prefix _ _ _ _ h L ltac:(pose proof (proj1 W);lia)) as R.
 set (l:=MatchExtract.cut z 115 3) in *.
 assert (B:0<=l<8) by exact (bitSlice_bounds 115 118 z).
 destruct (NpcDeepJalFifoTrace.origin _ _ _ _ _ _ R B P) as [Y X].
 pose proof (NpcDeepJalFifoLane.origin _ _ _ _ _ _ R B P) as A.
 split.
 - unfold NpcDeepJalWriteHistory.taken,PclenRead.lane_bit.
   change ((Z.shiftr (NpcDeepJalWriteBus.payload (cycle s h)) l mod 2^1=?1)=true).
   rewrite <-Z.bit0_mod,Z.shiftr_spec,Z.add_0_l,Y,D by lia. reflexivity.
 - unfold cycle in A,X. rewrite X,A. unfold NpcDeepJalFifoLane.pc.
   rewrite Z.add_mod_idemp_l by lia. exact E.
Qed.
Theorem written init env s j : DutTrace.legal init env s j ->
 fetch env s j -> NpcDeepJalWriteControl.fetch s j.
Proof.
 intros L B k l t m K I V Y C.
 exact (aligned_write init env s k _ (WbRobRetained.prefix _ _ _ _ k L ltac:(lia)) (B k l t m K I V Y C)).
Qed.
Theorem recover init env s j : DutTrace.legal init env s j ->
 fetch env s j -> NpcDeepJalFront.fetch s j.
Proof.
 intros L B k l t m K I V Y C.
 exact (NpcDeepJalWriteControl.recover init env s k _
  (WbRobRetained.prefix _ _ _ _ k L ltac:(lia)) (written _ _ _ _ L B k l t m K I V Y C)).
Qed.
End NpcDeepJalFifoControl.
