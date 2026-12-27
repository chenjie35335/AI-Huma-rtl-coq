From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots.
Import Frame Bus.
From Huma Require Import HumaDutEdge HumaDutFrame HumaDutFrontRetired HumaDutLoadCore HumaDutNpcDeepLdBrLive HumaDutNpcDeepLdIqActiveAge HumaDutNpcDeepLdIqMemory HumaDutNpcDeepLdIqNoSc HumaDutNpcDeepLdIqRelease HumaDutNpcDeepLdIqReturn HumaDutNpcDeepLdIqUnique HumaDutNpcDeepLdWindow HumaDutNpcDeepLoadTlbClass HumaDutNpcDeepPartSource HumaDutNpcDeepTagUnited HumaDutPipelineCoverage HumaDutPipelineJoint HumaDutPipelineLoadPfPort HumaDutPipelineSyncDrive HumaDutPipelineSyncOpcode HumaDutSqWbd HumaDutStq HumaDutStqFastTypeQAck HumaDutStqFastTypeQIdentity HumaDutStqFastTypeQOrigin HumaDutStqFastTypeQPeek HumaDutStqFastTypeQPendingHistory HumaDutStqFastTypeQPendingTools HumaDutStqFastTypeQPlain HumaDutStqFastTypeQPulse HumaDutStqFastTypeQRProof HumaDutStqFastTypeQRing HumaDutStqFastTypeQValid HumaDutStqFastTypeQWbPort HumaDutTrace HumaDutWbRobEnqueue HumaDutWbRobGeneration HumaDutWbRobLoadFire HumaDutWbRobRetained HumaDutStqFastTypeQFall HumaDutStqFastTypeQPulse HumaDutStqFastTypeQValid HumaDutStqFastTypeQSeen HumaDutStqFastTypeQBPayloadFault HumaDutStqFastTypeQAck HumaDutStqFastTypeQPendingTools HumaDutLoadCore.
Import LoadLogic.
From Huma Require Import HumaDutStqStaDeferred HumaDutStqStaVirtualTrace HumaDutStqStaHistory HumaDutStqArray HumaDutStqWrite HumaDutStqUpdate HumaDutPipelineSyncWire HumaDutReadZero.
Module PipelineDiagStaRead.
Import StqFastTypeQAck StqFastTypeQPendingTools.
Import StqFastTypeQFall StqFastTypeQPulse StqFastTypeQValid StqFastTypeQSeen.
Import StqFastTypeQBPayloadFault.
Lemma witness init env s k n i :
 DutTrace.legal init env s k -> (0<k)%nat -> (n<128)%nat ->
 (i<3)%nat -> flag (fst(s k)) (Stq.id (fst (StqFastTypeQPulse.gate i n)))=true ->
 let q:=target (fst(s k)) i in 0<=q<64 /\ StqFastTypeQIdentity.stored (fst(s k)) q=Z.of_nat n /\
   open_entry (fst(s k)) q /\ pending (fst(s k)) q=true.
Proof.
 intros L K N B W.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (select _ _ H i n B N W) as A.
 split;[exact (proj2 (scheduled _ _ H _ B (proj1 A)))|].
 split;[unfold StqFastTypeQIdentity.stored;rewrite <- (StqFastTypeQPeek.tag _ _ _ _ _ L B);exact (proj2 A)|].
 
 destruct (StqFastTypeQWbPort.selected _ _ H i B (proj1 (scheduled _ _ H _ B (proj1 A)))) as [X Y].
 split;[|now apply Z.eqb_eq]. split;[exact X|]. destruct (SqWbd.wbd (fst (s k)) (target (fst (s k)) i)) eqn:D;[|reflexivity].
 pose proof (StqFastTypeQPendingHistory.exclusive _ _ _ _ _ L ltac:(lia)
    (proj2 (scheduled _ _ H _ B (proj1 A))) D) as U.
 unfold StqFastTypeQPendingTools.pending in U. rewrite Y in U. discriminate.
Qed.
Definition cond i:=nth i [Stq.Pin 57582 427 704;Stq.Pin 57594 455 262;Stq.Pin 57604 481 915] (Stq.Pin 0 0 0).
Definition result i:=nth i [Stq.Pin 57583 431 439;Stq.Pin 57595 456 864;Stq.Pin 57606 483 58] (Stq.Pin 0 0 0).
Lemma circuit i: (i<3)%nat ->
 let f:=StqFastTypeQPulse.field i in let a:=StqUpdate.slice f 166 119 32 in
 Stq.at_pin (cond i) 1 /\ Stq.at_pin f 166 /\ Stq.drives (result i) 32 (VExprCond (Stq.ref (cond i)) a a).
Proof. intro I. do 3 (destruct i;[vm_compute;repeat split|]);lia. Qed.
Lemma payload init env s p i:DutTrace.legal init env s p -> (i<3)%nat ->
 word (fst(s p)) (Stq.id (result i))=StqStaHistory.addr env s p (target (fst(s p)) i).
Proof.
 intros L I. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
 destruct (circuit _ I) as [A [B C]].
 pose proof (StqWrite.fragment _ _ H _ 166 119 32 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) B) as V.
 pose proof (Stq.result _ _ H _ _ _ _ C (proj2 (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ C ltac:(lia)
   (StqWrite.flagbit _ _ H _ A) V V))) as X.
 destruct (StqWrite.flag_of _ _) in X; rewrite X;clear X.
 all:destruct (StqFastTypeQPeek.read _ _ H i I U) as [Q D];
   unfold StqWrite.grab; rewrite D;
   exact (eq_trans (StqArray.field_value _ _ 119 22 32 32 Q (StqStaDeferred.fields _ Q) ltac:(lia) ltac:(lia))
    (StqStaVirtualTrace.actual _ _ _ _ _ L Q)).
Qed.
End PipelineDiagStaRead.
