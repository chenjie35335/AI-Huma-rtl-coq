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
From Huma Require Import HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextDrobCheck.
From Huma Require Import HumaDutPtwNextDPaths.
From Huma Require Import HumaDutPtwNextDChoice HumaDutPtwNextDSolve.
From Huma Require Import HumaDutPtwNextDChain HumaDutNpcDeepStaTlbPath HumaDutNpcDeepStaTlbChainPpn HumaDutNpcDeepStaTlbSource HumaDutPipelineDataPath.
From Huma Require Import HumaDutLoadCore HumaDutPc HumaDutReadRoute HumaDutPtwNextDirect HumaDutPtwNextHit HumaDutNpcDeepLoadTlbPort HumaDutMatchDiagTrace HumaDutStqWrite HumaDutResultCheck HumaDutPipelineDataRelay.
From Huma Require Import HumaDutPipelineDataTag.
From Huma Require Import HumaDutPipelineDataBit HumaDutNpcDeepStaTlbWrite HumaDutPtwNextDWrite HumaDutStq.
From Huma Require Import HumaDutPipelineDataMatch HumaDutPipelineDataHeight HumaDutPipelineDataChain HumaDutPtwNextDport HumaDutPtwNextDFlow HumaDutNpcDeepLoadTlbChannel.
From Huma Require Import HumaDutPipelineDataVerified HumaDutPipelineDataBypassConsumed.
From Huma Require Import HumaDutNpcDeepLoadTlbAlive HumaDutNpcDeepStaTlbAlive HumaDutNpcDeepStaTlbLdGate HumaDutNpcDeepStaTlbCompete.
From Huma Require Import HumaDutPipelineDataBypassFire HumaDutNpcDeepStaTlbMux.
From Huma Require Import HumaDutPipelineDataBypassSignals.
From Huma Require Import HumaDutNpcDeepLoadTlbConsumed HumaDutNpcDeepStaTlbConsumed.
Module PipelineDataBypassMatch.
Import PipelineDataBypassFire PtwDPaths PtwDChoice PtwDChain PtwDSolve PipelineDataBypassConsumed.
Lemma choice d st i (H:observed d st) (I:(i<7)%nat) : flag st (id(PtwDport.bypass(chan i)))=true ->
 flag st (id(refill i))=true \/ flag st (snd(dest(route i)))=true.
Proof.
 assert (P:exists c, id c=snd(dest(route i)) /\ atwidth c 1 /\ atwidth (refill i) 1 /\
  drives (PtwDport.bypass(chan i)) 1 (VExprBinOp VBinLOr (op (refill i)) (op c))).
 { destruct i;[exists (NpcDeepLoadTlbConsumed.consumed 0%nat);vm_compute;repeat constructor|].
   destruct i;[exists (NpcDeepLoadTlbConsumed.consumed 1%nat);vm_compute;repeat constructor|].
   destruct i;[exists (NpcDeepLoadTlbConsumed.consumed 2%nat);vm_compute;repeat constructor|].
   destruct i;[exists (NpcDeepLoadTlbConsumed.consumed 3%nat);vm_compute;repeat constructor|].
   destruct i;[exists (NpcDeepStaTlbConsumed.consumed 0%nat);vm_compute;repeat constructor|].
   destruct i;[exists (NpcDeepStaTlbConsumed.consumed 1%nat);vm_compute;repeat constructor|].
   destruct i;[exists (NpcDeepStaTlbConsumed.consumed 2%nat);vm_compute;repeat constructor|]. lia. }
 destruct P as (c&<-&A&B&C).
 rewrite (ReadRoute.bit_value _ _ _ _ (PtwNext.lor _ _ H _ _ _ _ _ _ _ C
  (tap_bit _ _ H _ _ _ B) (tap_bit _ _ H _ _ _ A))). apply orb_true_iff.
Qed.
Lemma origin d st i (H:observed d st) (U:routed d st) (I:(i<7)%nat)
 (V:PipelineDataBypassSignals.sent st i) (B:flag st (id(PtwDport.bypass(chan i)))=true):
 flag st (id(refill i))=true \/ PipelineDataMatch.va st i=word st 271558.
Proof.
 destruct (choice _ _ _ H I B) as [R|C];[now left|right].
 apply (PipelineDataTag.found _ _ _ H I).
 destruct (sense st _) eqn:M;[reflexivity|].
 pose proof (proj1 (forallb_forall _ _) checked i (proj2 (in_seq 7 0 i) ltac:(lia))) as G.
 unfold PipelineDataBypassFire.verify in G. rewrite !andb_true_iff in G. destruct G as [[G X] Y].
 assert (T:holds st (fs i)).
 { intros p b [A|A];[injection A as <- <-;exact M|].
   apply in_map_iff in A as (r&E&J). injection E as <- <-.
   pose proof (proj1 (forallb_forall _ _) G r J) as D.
   unfold check1 in D. rewrite PtwDSolve.restore in D.
   destruct (sense st r) eqn:S;[|reflexivity].
   assert (W:holds st [(r,true)]) by (intros u z [F|[]];injection F as <- <-;exact S).
   pose proof (PtwDChoice.sound _ _ H U _ _ _ W D) as A.
   pose proof (PtwDFlow.low _ _ A). congruence. }
 unfold check2 in X,Y. rewrite PtwDSolve.restore in X,Y.
 pose proof (PtwDFlow.low _ _ (PtwDChoice.sound _ _ H U _ _ _ T X)) as P.
 pose proof (PtwDFlow.low _ _ (PtwDChoice.sound _ _ H U _ _ _ T Y)) as Q.
 destruct (PipelineDataBypassSignals.any _ _ _ H I V);congruence.
Qed.
End PipelineDataBypassMatch.
