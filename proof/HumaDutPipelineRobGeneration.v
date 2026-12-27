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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutWbRobRest HumaDutWbRobEdge HumaDutWbRobRetained HumaDutWbRobAlloc
 HumaDutMatchTree HumaDutMatchDispatch HumaDutMatchMux HumaDutMatchRoutes HumaDutMatchLatch
 HumaDutMatchPath HumaDutStqWrite HumaDutCapture.
From Huma Require Import HumaDutGprOriginCert HumaDutGprOriginEdge HumaDutWbRobOrigin.
From Huma Require Import HumaDutGprCommit HumaDutWb HumaDutRobMask HumaDutRobFlags
 HumaDutCsrIrq HumaDutRobDoneIndex HumaDutRobDoneBase HumaDutRobDoneCursor HumaDutRobDonePort
 HumaDutRobDonePhysical HumaDutSqNextFields HumaDutSqNextEntries HumaDutGprOriginDispatch
 HumaDutWbRobCapture HumaDutMatchHistory HumaDutMatchReplay HumaDutMatchWrite.
From Huma Require Import HumaDutGprOrigin HumaDutStqFastTypePfCert HumaDutStqFastTypePfEdge HumaDutStqFastTypePfDispatch.
From Huma Require Import HumaDutWbRobNonzero HumaDutWbRobGeneration HumaDutWbRobEnqueue
 HumaDutWbRobResident HumaDutWbRobOwned HumaDutWbRobOwner HumaDutRobDoneHistory
 HumaDutLdOwnerOrigin HumaDutMemReady HumaDutPipelineRobGenerationEdge HumaDutPipelineRobGenerationMux.
Module PipelineRobGeneration.
Import WbRobRetained.
Lemma stored init env s j n t m :
 DutTrace.legal init env s j -> (n<128)%nat -> WbRobNonzero.allocated_lane s j n t m ->
 (forall p,(S t<=p<j)%nat -> flag (fst(s p)) PhysicalGuard.running=true) ->
 PipelineRobGenerationEdge.stored (fst(s j)) n=snd (LdOwnerOrigin.assigned (fst(s(S t))) m).
Proof.
 intros L N [[T [A U]] M] R. unfold WbRobOwner.allocated in A.
 revert L T U R. induction j as [|j IH];intros L T U R;[lia|].
 rewrite (PipelineRobGenerationEdge.capture _ _ _ _ _ L N),(R j ltac:(lia)).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Nat.eq_dec j (S t)) as [->|D].
 - rewrite A. destruct (Frame.at_edge _ _ _ _ P) as [d H].
   exact (PipelineRobGenerationMux.incoming _ _ _ _ H N M).
 - rewrite (U j ltac:(lia)). apply (IH P);[lia|intros p B;apply U;lia|intros p B;apply R;lia].
Qed.
Theorem retired init env s j i t m :
 DutTrace.legal init env s j -> (i<8)%nat ->
 WbRobNonzero.allocated_lane s j (RobPhysical.index (fst(s j)) i) t m ->
 (forall p,(S t<=p<j)%nat -> flag (fst(s p)) PhysicalGuard.running=true) ->
 MemReady.rob_flag (fst(s j)) i=snd (LdOwnerOrigin.assigned (fst(s(S t))) m).
Proof.
 intros L I A R. pose proof (proj1 (proj1 A)) as T. destruct j as [|j];[lia|].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (RobCursor.on_trace _ _ _ _ L) as V.
 unfold MemReady.rob_flag. rewrite (RobPhysical.read _ _ _ H V I).
 set (st:=fst(s(S j))). set (n:=RobPhysical.index st i).
 assert (N:(n<128)%nat) by exact (proj1 (RobPort.coordinates _ _ V I)).
 rewrite <- (stored _ _ _ _ _ _ _ L N A R).
 assert (B:(n mod 8 < 8)%nat) by (apply Nat.mod_upper_bound;lia).
 assert (C:(n/8 < 16)%nat) by (apply Nat.div_lt_upper_bound;lia).
 exact (SqNextFields.read d st H (n mod 8) (n/8) 26
   (SqNextEntries.start (n mod 8) (n/8)+23) 1 B C eq_refl).
Qed.
Theorem origin init env s j i t m :
 DutTrace.legal init env s j -> (i<8)%nat ->
 WbRobGeneration.origin env s j (RobPhysical.index (fst(s j)) i) t m ->
 MemReady.rob_flag (fst(s j)) i=snd (LdOwnerOrigin.assigned (fst(s(S t))) m).
Proof.
 intros L I O. destruct (WbRobGeneration.held _ _ _ _ _ _ O) as (T&N&U&V).
 apply (retired _ _ _ _ _ _ _ L I).
 - exact (conj (proj1 (proj1 (WbRobGeneration.packet _ _ _ _ _ _ _ L O))) (proj2 O)).
 - intros p P. apply (WbRobResident.reset_free _ _ _ _ (RobPhysical.index (fst(s j)) i)
      (prefix _ _ _ _ (S p) L ltac:(lia))).
   destruct (Nat.eq_dec (S p) j) as [->|D];[exact V|apply U;lia].
Qed.
End PipelineRobGeneration.
