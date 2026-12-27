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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
From Huma Require Import HumaDutStqHistory HumaDutStoreBus HumaDutStoreDecode
 HumaDutStoreDecodeData HumaDutLoadAddress.
From Huma Require Import HumaDutStqCommit HumaDutStqGates0 HumaDutStqGates1
  HumaDutStqEffects HumaDutLoadHistory HumaDutLoadFetch HumaDutLoadDecode
  HumaDutNpc HumaDutNpcRob HumaDutEdgeRetire.
Import StqTrace StqCommit StqHistory StqWrite.
From Huma Require Import HumaDutStqProtocol HumaDutReadRoute.
Import StqProtocol LoadLogic.
From Huma Require Import HumaDutSqWbd HumaDutSqCursor.
Import SqWbd SqCursor.
From Huma Require Import HumaDutSqGates.
Import SqGates.
From Huma Require Import HumaDutSqPrefix HumaDutCsrIrq HumaDutLdEnable HumaDutRobFlags.
From Huma Require Import HumaDutSqFlush HumaDutUpstream.
From Huma Require Import HumaDutDest HumaDutReclaim.
Import StqUpdate.
From Huma Require Import HumaDutSqNextEntries.
Import SqNextEntries.
From Huma Require Import HumaDutSqNextCert HumaDutSqNextAlloc.
Import SqNextCert SqNextAlloc.
From Huma Require Import HumaDutSqNextValid HumaDutSqNextFields HumaDutRetire.
Import SqNextValid.
From Huma Require Import HumaDutSqNormal HumaDutNoWrite HumaDutLdStep HumaDutRdStep HumaDutChecker
  HumaDutRead HumaDutReadLanes HumaDutReadZero HumaDutRetire HumaDutFetchLine HumaDutLdTrace HumaDutCapture0.
From Huma Require Import HumaDutMemStep HumaDutStqDataHistory HumaDutStqDataBridge.
From Huma Require Import HumaDutStqDataMem HumaDutSqNextPermit.
From Huma Require Import HumaDutSqNextMem HumaDutStqDataIssue HumaDutStqDataExecute.
From Huma Require Import HumaDutStqDataFinal.
From Huma Require Import HumaDutSqNextUpdate HumaDutSqNextDispatch HumaDutPriority HumaDutRobDonePhysical.
Import SqNextUpdate SqNextDispatch.
From Huma Require Import HumaDutSqNextReplay HumaDutSqNextWaveCert HumaDutSqNextWaves
 HumaDutSqNextMonitors HumaDutSqNextSignals HumaDutSqNextCollision.
From Huma Require Import HumaDutSqNextGeneration.
Import SqNextGeneration SqNextSignals.
From Huma Require Import HumaDutExLoadMux HumaDutExLoadArray HumaDutExLoadMeta
 HumaDutExLoadObserver HumaDutExLoadPort HumaDutExLoadQueue HumaDutExLoadResponse
 HumaDutExLoadFinal HumaDutReadZero HumaDutPc.
Import SqNextSensors SqNextSignals.
From Huma Require Import HumaDutLdOwnerRead.
Import LdOwnerRead.
From Huma Require Import HumaDutLdOwnerPins.
Import LdOwnerPins.
From Huma Require Import HumaDutLdOwnerPaths HumaDutLdOwnerHistory HumaDutLdOwnerUpdate HumaDutStqDataReg.
Import LdOwnerPaths LdOwnerHistory LdOwnerUpdate.
From Huma Require Import HumaDutMatchPath.
From Huma Require Import HumaDutLdOwnerMux.
Import LdOwnerMux.
From Huma Require Import HumaDutLdOwnerEnable HumaDutLdOwnerWinner.
From Huma Require Import HumaDutLdOwnerMatrix.
Import LdOwnerMatrix.
From Huma Require Import HumaDutLdOwnerClass.
Import LdOwnerClass.
From Huma Require Import HumaDutLdOwnerMatrixRead HumaDutMatchDispatch HumaDutRobDoneDispatch.
Import LdOwnerMatrixRead.
From Huma Require Import HumaDutRobDoneTally HumaDutRobDoneEnqueue HumaDutLdOwnerOrigin.
From Huma Require Import HumaDutLdOwnerRank.
Import LdOwnerRank LdOwnerOrigin.
Module LdOwnerShift.
Definition ordinal (p:decoder*src) := Z.to_nat ((id (kind (fst p)) - 235518) / 35).
Definition sh e := VExprBinOp VBinShl (RV.lit 8 1)
 (VExprCond (VExprBinOp VBinLt e (RV.lit 32 8)) e (RV.lit 32 8)).
Definition layout_ok (p:decoder*src) :=
 let i := ordinal p in let u := fst p in
 (i<8)%nat /\ linked p i /\ id (ready u) = nth i RobTally.send 0 /\
 active u = source i /\
 drives (onehot u) 8 (sh (slice (acc i 7) 4 0 3)).
Lemma axes : Forall layout_ok lanes.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Lemma distinct : NoDup (map ordinal lanes).
Proof.
 change (NoDup [7;6;5;4;3;2;1;0]%nat). repeat constructor;cbn;intuition discriminate.
Qed.
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Lemma shifted e n : 0<=n<8 -> ev d st e = value 3 n ->
 ev d st (RV.resize 8 (sh e)) = value 8 (2^n).
Proof.
 intros B A. unfold ev,sh,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in A. rewrite A.
 assert (n=0 \/ n=1 \/ n=2 \/ n=3 \/ n=4 \/ n=5 \/ n=6 \/ n=7) as
   [->|[->|[->|[->|[->|[->|[->| ->]]]]]]] by lia;reflexivity.
Qed.
Lemma power i p : (i<8)%nat -> drives p 8 (sh (slice (acc i 7) 4 0 3)) ->
 good d st 8 (ref p) (2^(rank st i)).
Proof.
 intros I T. destruct (LdOwnerRank.valid i 7 I ltac:(lia)) as [_ D].
 assert (K:member (row_at cells) (acc i 7) 4).
 { unfold member. unfold drives in D. cbv zeta in D. rewrite D. split;reflexivity. }
 destruct (fragment d st H _ 4 0 3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) K) as [_ V].
 assert (R:0<=rank st i<8) by (unfold rank;pose proof (RobTally.range (req st) i);lia).
 unfold grab in V. rewrite (Stq.result d st H _ _ _ _ D (proj2 (total d st H i I))),
    cut_zero,(Z.mod_small (rank st i) (2^3) R) in V by lia.
 split;[split;[apply Z.pow_nonneg;lia|apply Z.pow_lt_mono_r;lia]|].
 exact (compute d st H _ _ _ _ _ _ T (shifted _ _ R V)).
Qed.
Lemma issued p n i t : 0<=i<8 -> layout p t -> active p = source (Z.to_nat n) ->
 0<=n<8 -> drives (onehot p) 8 (sh (slice (acc (Z.to_nat n) 7) 4 0 3)) ->
 choice st i p = true -> req st (Z.to_nat n)=true /\ i=rank st (Z.to_nat n).
Proof.
 intros I (_ & _ & M & K & _ & _ & _ & _ & _ & _ & _ & _ & Y & Z & Q) A N S G.
 pose proof (power (Z.to_nat n) _ ltac:(lia) S) as W.
 pose proof (StqWrite.flagbit d st H _ (proj1 (LdOwnerRank.valid (Z.to_nat n) (Z.to_nat n) ltac:(lia) ltac:(lia)))) as U.
 rewrite A in Y.
 pose proof (Stq.conjunction _ _ H _ _ _ _ _ Y U (StqWrite.flagbit _ _ H _ K)) as E1.
 pose proof (Stq.conjunction _ _ H _ _ _ _ _ Z E1 (StqWrite.flagbit _ _ H _ M)) as E2.
 pose proof (mux d st H _ _ _ _ _ _ _ _ _ 0 Q ltac:(lia) E2 W
   (conj (A:=0<=0<2^8) ltac:(lia) eq_refl)) as U0.
 pose proof (Stq.result _ _ H _ _ _ _ Q (proj2 U0)) as Z0.
 unfold choice,grab,cut in G. apply andb_true_iff in G as [_ G]. rewrite Z0,Reclaim.extract in G by lia.
 destruct (_ && _) eqn:F;[|rewrite Z.bits_0 in G;discriminate].
 rewrite !andb_true_iff in F. split;[exact (proj1 (proj1 F))|].
 destruct (Z.eq_dec i (rank st (Z.to_nat n)));[assumption|].
 rewrite Z.pow2_bits_false in G by lia. discriminate.
Qed.
End Run.
End LdOwnerShift.
