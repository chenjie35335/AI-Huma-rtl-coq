From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutFetchLine.

From Huma Require Import HumaDutSeqFetch HumaDutPclenShared HumaDutMatchSource
 HumaDutMatchFtqRead HumaDutMatchFtqOrigin HumaDutMatchFront HumaDutStq
 HumaDutNpcTrace HumaDutGprOrigin HumaDutGprOriginCert HumaDutGprCommit
 HumaDutGprSplit HumaDutGprTrace HumaDutNoWriteTrace HumaDutNoWrite HumaDutWb
 HumaDutGprAddr HumaDutGprData HumaDutRobFlags HumaDutRetire HumaDutCsrIrq
 HumaDutRobMask HumaDutReadTrace HumaDutStqProtocol HumaDutChecker HumaDutMatchReplay.

From Huma Require Import HumaDutSequential HumaDutGprPermit HumaDutGprOriginLink HumaDutGprOriginMatch.

Module GprNoRd.
Import Sequential.
Definition kind x := x mod 128=35 \/ x mod 128=99.
Lemma permit start env s j i :
 DutTrace.legal start env s j -> (i<8)%nat -> kind (MatchReplay.dispatched s j i) ->
 GprOrigin.get (GprOrigin.source s j i) GprOriginCert.Permit<>1.
Proof.
 intros P I D.
 destruct (Z.eq_dec (GprOrigin.source s j i) 0) as [Z|N].
 - rewrite Z,GprOrigin.zero. discriminate.
 - destruct j;[exfalso;apply N;reflexivity|].
   rewrite (GprOriginLink.same_packet _ _ _ _ i P I N) in D.
   rewrite (GprPermit.no_write _ _ _ _ _ P D). discriminate.
Qed.
Theorem all start env s j n :
 DutTrace.legal start env s (S j) ->
 let old:=fst (s j) in let st:=fst (s (S j)) in let i:=Slots.slot (env (S j)) in
 (62<=n<=70)%nat ->
 (Priority.event (env j) (env (S j)) old i ->
   kind (fetch env s j i) /\ MatchReplay.dispatched s j i=fetch env s j i) ->
 PhysicalEvent.passes st n.
Proof.
 intros L old st i N K.
 destruct (le_dec n 66) as [B|B].
 - refine (GprSplit.on_trace _ _ _ _ n L N _). intro E.
   unfold GprSplit.needs. rewrite (proj2 (Nat.leb_le _ _) B).
   intros _ _ _ A.
   apply (proj2 (MatchSource.reduce_match _ _ _ _ L E));[|exact (or_intror A)].
   intros _. exact (proj2 (K E)).
 - refine (Sequential.no_rd _ _ _ _ n L ltac:(lia) _). intro E.
   destruct (K E) as [Y D]. split;[exact Y|]. intro.
   apply (permit _ _ _ _ _ (DutEdge.previous _ _ _ _ L) (proj1 (Slots.on_trace _ _ _ _ L))).
   fold i. now rewrite D.
Qed.
End GprNoRd.
