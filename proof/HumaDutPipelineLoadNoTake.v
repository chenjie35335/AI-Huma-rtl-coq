From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutArbBus HumaDutExLoadResponse.
From Huma Require Import HumaDutExLoadAgSelect HumaDutStq.
From Huma Require Import HumaDutNpcDeepLdIqLsuValid.
From Huma Require Import HumaDutNpcDeepLdIqLsuStage.
From Huma Require Import HumaDutNpcDeepLdIqLsuPairs.

From Huma Require Import HumaDutPipelineWritePriority HumaDutPipelineWriteEvidence HumaDutPipelineWriteMixed HumaDutPipelineWriteLaunch.

From Huma Require Import HumaDutPipelineLoadGroup HumaDutPipelineWriteWinner
 HumaDutPipelineOverlap HumaDutPipelineWriteRows HumaDutPipelineWriteMux
 HumaDutPipelineWriteIndex HumaDutNpcDeepLdIqLsuHasData HumaDutExMulCapture
 HumaDutPipelineLoadRawBypass HumaDutPipelineLoadFallback HumaDutPipelineLoadSample
 HumaDutNpcBankCheck HumaDutNpcDeepLdEval HumaDutResultCheck HumaDutExLoadMux.
From Huma Require Import HumaDutPipelineLoadNoTakeState HumaDutPipelineLoadNoTakeWake
 HumaDutPipelineLoadNoTakePort HumaDutPipelineLoadTake HumaDutPipelineLoadDevicePort
 HumaDutPipelineLoadWordMux HumaDutNpcDeepLdKeep HumaDutExLoadLast HumaDutExLoadAgIssue
 HumaDutPipelineLoadNormalSingle HumaDutPipelineLoadNormalPort HumaDutPipelineLoadPaSelect.
Module PipelineLoadNoTake.
Import PipelineLoadRawBypass PipelineLoadNoTakePort.
Theorem inactive init env s k q:DutTrace.legal init env s k -> 0<=q<64 ->
 NpcDeepLdKeep.state (fst(s k)) q=9 -> PipelineLoadSample.taking (fst(s k)) q=false.
Proof.
 intros L Q V. destruct (ExLoadMux.frame _ _ _ _ L) as [d [H U]].
 set (st:=fst(s k)) in *.
 destruct (PipelineLoadNoTakeState.closed _ _ _ H U Q V) as [Bank [Cache Park]].
 pose proof (PipelineLoadNoTakeWake.idle _ _ _ H Q Park) as Rp.
 destruct (PipelineLoadTake.controls _ _ _ H Q) as [Mm Rs].
 assert (Device:PipelineLoadWordMux.device st q=false).
 { destruct (PipelineLoadWordMux.device st q) eqn:B;[|reflexivity].
   pose proof (PipelineLoadDevicePort.active _ _ _ H Q B). lia. }
 pose proof (proj1 (forallb_forall _ _) PipelineLoadRawBypass.checked (Z.to_nat q) ltac:(apply in_seq;lia)) as X.
 unfold PipelineLoadRawBypass.test in X. rewrite Z2Nat.id in X by lia. cbv zeta in X.
 rewrite !andb_true_iff in X. destruct X as [[[[[[[[A B0] C] D] E] G] J] Y] _].
 apply Z.eqb_eq in Y. unfold PipelineLoadSample.taking. rewrite <-Y.
 pose proof (fun i=>disabled _ _ H q i Q Bank) as Z.
 pose proof (outer _ _ H U _ _ _ J (Z 14%nat ltac:(lia)) I) as a.
 pose proof (outer _ _ H U _ _ _ G (Z 15%nat ltac:(lia)) a) as b.
 pose proof (outer _ _ H U _ _ _ E (Z 16%nat ltac:(lia)) b) as c.
 pose proof (outer _ _ H U _ _ _ D (Z 17%nat ltac:(lia)) c) as e.
 pose proof (bypass _ _ H _ _ _ C Rp e) as f.
 pose proof (bypass _ _ H _ _ _ B0 (eq_trans Rs Cache) f) as g.
 exact (bypass _ _ H _ _ _ A (eq_trans Mm Device) g).
Qed.
Theorem issued init env s k n b:DutTrace.legal init env s k -> ExLoadLast.issued (fst(s k)) n b ->
 let e:=fst(s k) in let q:=ExLoadAgIssue.slot e b in
 NpcDeepLdKeep.state e q=9 -> PipelineLoadSample.taking e q=false.
Proof. intros L T e q V. exact (inactive _ _ _ _ _ L (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ L T)) V). Qed.
Theorem fresh init env s p n b:DutTrace.legal init env s (S p) -> ExLoadLast.issued (fst(s(S p))) n b ->
 let d:=fst(s p) in let e:=fst(s(S p)) in let q:=ExLoadAgIssue.slot e b in
 NpcDeepLdKeep.state e q=9 -> PipelineLoadWordMux.device d q=false -> PipelineLoadPaSelect.hit d q=false ->
 PipelineLoadNormalPort.isolated d q -> PipelineLoadNormalSingle.fresh s (S p) q.
Proof.
 intros L T d e q V D A I. exists p.
 exact (conj eq_refl (conj V (conj (issued _ _ _ _ _ _ L T V) (conj D (conj A I))))).
Qed.
End PipelineLoadNoTake.
