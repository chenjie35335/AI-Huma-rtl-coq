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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutPtwNextEdge.
Import PtwEdge.
From Huma Require Import HumaDutPtwNextLevel HumaDutPtwNextReg.
From Huma Require Import HumaDutPtwNextVpn.
From Huma Require Import HumaDutPtwNextAddress.
Import PtwAddress.
From Huma Require Import HumaDutPtwNextHit.
Import PtwHit.
From Huma Require Import HumaDutPtwNextState.
Import PtwState.
From Huma Require Import HumaDutPtwNextFsm HumaDutPtwNextRoute.
Import PtwFsm PtwRoute PtwVpn.
From Huma Require Import HumaDutPtwNextPacket.
Import PtwPacket.
From Huma Require Import HumaDutPtwNextClient.
Import PtwClient.
From Huma Require Import HumaDutPtwNextSave HumaDutReadTree.
Import PtwSave.
From Huma Require Import HumaDutPtwNextPublish HumaDutPtwNextHistory HumaDutPtwNextPair.
Import PtwPublish PtwHistory PtwPair.
From Huma Require Import HumaDutPtwNextResponse.
Import PtwResponse.
From Huma Require Import HumaDutPtwNextValid HumaDutPtwNextKeep HumaDutPtwNextAligned.
From Huma Require Import HumaDutPtwNextControl HumaDutPtwNextTags HumaDutPtwNextClass.
Import PtwControl PtwTags PtwClass.
From Huma Require Import HumaDutPtwNextPayload HumaDutMatchFtqLogic.
From Huma Require HumaWalkPte HumaPtw.
Import PtwPayload.
From Huma Require Import HumaDutPtwNextResult.
From Huma Require HumaPtwAccess.
From Huma Require Import HumaDutPtwNextAccess.
Import PtwAccess.
From Coq Require Import btauto.Btauto.
From Huma Require Import HumaDutPtwNextData HumaDutPtwNextDPaths HumaDutStqWrite.
From Huma Require Import HumaDutPipelineDataPermPins.
From Huma Require Import HumaDutPipelineDataPermGate HumaDutPtwNextDChoice HumaDutPtwNextDSolve HumaDutPtwNextDrobCheck
 HumaDutNpcDeepLoadTlbAlive HumaDutNpcDeepStaTlbAlive HumaDutNpcDeepLoadTlbReply HumaDutNpcDeepStaTlbReply
 HumaDutNpcDeepLoadTlbPort HumaDutNpcDeepStaTlbPort HumaDutNpcDeepLoadTlbLane HumaDutNpcDeepStaTlbLane
 HumaDutNpcDeepStaTlbMode HumaDutPipelineDataBypassConsumed.
Module PipelineDataPermChosen.
Import PtwDrobCheck PtwDPaths PtwDChoice PtwDSolve PipelineDataPermPins PipelineDataBypassConsumed.
Definition tree i:=if Nat.ltb i 4 then NpcDeepLoadTlbAlive.tree i else NpcDeepStaTlbAlive.tree (i-4).
Definition bank i:=if Nat.ltb i 4 then NpcDeepLoadTlbLane.hit (NpcDeepLoadTlbLane.wires i) else NpcDeepStaTlbLane.hit (NpcDeepStaTlbLane.wires (i-4)).
Definition outp i:=if Nat.ltb i 4 then NpcDeepLoadTlbLane.code (NpcDeepLoadTlbLane.wires i) else NpcDeepStaTlbLane.code (NpcDeepStaTlbLane.wires (i-4)).
Definition offp i:=if Nat.ltb i 4 then NpcDeepLoadTlbLane.off (NpcDeepLoadTlbLane.wires i) else NpcDeepStaTlbLane.off (NpcDeepStaTlbLane.wires (i-4)).
Definition canon i:=if Nat.ltb i 4 then NpcDeepLoadTlbLane.noncanon (NpcDeepLoadTlbLane.wires i) else NpcDeepStaTlbLane.noncanon (NpcDeepStaTlbLane.wires (i-4)).
Definition test f g i:=PtwDChoice.check f g (tree i) [((id (bank i),0),true);((id(code(lane i)),0),false);((id(offp i),0),false);((id(canon i),0),false)] (Some(id(outp i),0)).
Lemma checked:forallb (test (cache cells (NpcDeepLoadTlbAlive.pages ++ NpcDeepStaTlbAlive.pages))
  (cache inputs [2;3]%nat)) (seq 0 7)=true.
Proof. vm_compute;reflexivity. Qed.
Definition cached st i:=flag st (id(bank i)).
Lemma choice d st i (H:observed d st) (U:routed d st) (I:(i<7)%nat)
 (M:NpcDeepStaTlbMode.direct st=false) (V:valid st i) (C:cached st i=true):
 PipelineDataPermGate.good_access (PipelineDataPermGate.flags st (lane i))
 (effective st false) (word st 235490) (Nat.leb 4 i)=true.
Proof.
 apply (PipelineDataPermGate.check _ _ _ _ H (PipelineDataPermPins.checked i I)).
 destruct (sense st _) eqn:A;[reflexivity|].
 pose proof (proj1 (forallb_forall _ _) checked i (proj2(in_seq 7 0 i) ltac:(lia))) as Y.
 unfold test in Y. rewrite PtwDSolve.restore in Y.
 assert (T:flag st (id(offp i))=false /\ flag st (id(canon i))=false /\ pick st 1 (ReadZero.t (outp i) 2 0)=1).
 { unfold valid in V. unfold outp,offp,canon. destruct (Nat.ltb i 4) eqn:D.
   - apply Nat.ltb_lt in D. destruct (NpcDeepLoadTlbReply.accepted _ _ _ H U D V M) as (B&K&D0&_);auto.
   - apply Nat.ltb_ge in D. destruct (NpcDeepStaTlbReply.accepted _ _ (i-4)%nat H U ltac:(lia) V M) as (B&K&D0&_);auto. }
 destruct T as [J [K T]].
 assert (W:atwidth (bank i) 1 /\ atwidth (offp i) 1 /\ atwidth (canon i) 1) by (clear - I;do 7 (destruct i;[vm_compute;repeat constructor|]);lia).
 destruct W as (W1&W2&W3).
 assert (F:holds st [((id(bank i),0),true);((id(code(lane i)),0),false);((id(offp i),0),false);((id(canon i),0),false)]).
 { intros p b [G|[G|[G|[G|[]]]]];injection G as <- <-.
   - exact (eq_trans (NpcDeepLoadTlbPort.sense_of _ _ _ H W1) C).
   - exact A.
   - exact (eq_trans (NpcDeepLoadTlbPort.sense_of _ _ _ H W2) J).
   - exact (eq_trans (NpcDeepLoadTlbPort.sense_of _ _ _ H W3) K). }
 pose proof (PtwDChoice.sound _ _ H U _ _ _ F Y) as Z0.
 change (bitSlice (word st (id(outp i))) 0 (0+1)=1) in T.
 change (Z.testbit (word st (id(outp i))) 0=false) in Z0.
 rewrite <- Reclaim.extract in Z0 by lia. rewrite T in Z0. discriminate.
Qed.
End PipelineDataPermChosen.
