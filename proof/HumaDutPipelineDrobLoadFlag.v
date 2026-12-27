From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.

Import Bus ReadZero.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutExLoadMux.
Import ExLoadMux.

From Huma Require Import HumaDutExLoadPort HumaDutCapture HumaDutLdOwnerRead
 HumaDutNpcDeepLdIqLsuStage HumaDutNpcDeepLdIqLsuPairs.
Import Select NpcDeepLdIqLsuStage.
From Huma Require Import HumaDutPipelineEpochArray HumaDutPipelineEpochAccess.
From Huma Require Import HumaDutPipelineEpoch HumaDutExLoadArray HumaDutExLoadMeta
 HumaDutNpcDeepStaTlbPins HumaDutStqWrite.
From Huma Require Import HumaDutNpcDeepStaTlbLdArray.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutNpcDeepLdSample HumaDutWbRobRetained.
Import WbRobRetained.
From Huma Require Import HumaDutStqWrite HumaDutNpcDeepLdArrival HumaDutLdOwnerHistory.
Import NpcDeepLdSample.
From Huma Require Import HumaDutNpcDeepLdWindow HumaDutStqFastTypeQPlain.
Import NpcDeepLdWindow NpcDeepLdArrival.
From Huma Require Import HumaDutNpcDeepLdIqUnique.

From Huma Require Import HumaDutNpcDeepLdIqGuard.
Import StqWrite LdOwnerHistory NpcDeepLdIqGuard.

From Huma Require Import HumaDutWbRobNonzero.

Import WbRobRetained NpcDeepLdWindow.

From Huma Require Import HumaDutNpcDeepLdIqActiveAge HumaDutNpcDeepLdIqRelease
 HumaDutNpcDeepLdIqReturn HumaDutPipelineJoint HumaDutPipelineCoverage HumaDutLdOwnerHistory.
From Huma Require Import HumaDutExLoadLast HumaDutExLoadResolve.

From Huma Require Import HumaDutExLoadAgHistory HumaDutExLoadOrigin HumaDutExLoadObserver.

From Huma Require Import HumaDutPipelineLoadAgDecode HumaDutPipelineLoadAgLatch HumaDutPipelineAgPacket
 HumaDutPipelineLoadPaAccept HumaDutCsrPathFlow HumaDutCsrPathIqRs1 HumaDutExLoadAgIssue
 HumaDutNpcDeepLdIqLsuPort HumaDutNpcDeepLdAg HumaDutExLoadAgHistory HumaDutExLoadAgFinal HumaDutNpcDeepLdSample.
From Huma Require Import HumaDutNpcDeepLdIqAgAge HumaDutNpcDeepLdIqLsuBack HumaDutNpcDeepLdArrival.
From Huma Require Import HumaDutNpcDeepSrcFlow.
From Huma Require Import HumaDutLdOwnerRead HumaDutWbRobGeneration HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutLdOwnerUpdate HumaDutWbRobEdge.
From Huma Require Import HumaDutPipelineDrobLd HumaDutNpcDeepStaTlbLdLive HumaDutNpcDeepStaTlbOwner HumaDutNpcDeepStaTlbPins HumaDutNpcDeepLdIqLsuFault HumaDutLdOwnerHistory HumaDutNpcDeepLdIqLsuBack.

From Huma Require Import HumaDutPipelineDrobFlag HumaDutPipelineLoadGeneration HumaDutNpcDeepStaTlbLdLive
 HumaDutNpcDeepStaTlbLdGate HumaDutPipelineRobGeneration HumaDutPipelineDrobLdAge.
From Huma Require Import HumaDutLdOwnerOrigin HumaDutNpcDeepLdKeep.
Module PipelineDrobLoadFlag.
Import ExLoadPort NpcDeepStaTlbLdArray.
Local Opaque ExLoadArray.array.
Lemma read d st i:observed d st -> routed d st -> (14<=i<18)%nat ->
 PipelineDrobFlag.read st (NpcDeepStaTlbPins.destination (lane i))=LdOwnerRead.owner_flag st (row st i).
Proof.
 intros H U I. destruct (checked _ I) as (P&A&C&X&M&Y&T&F).
 destruct (PipelineEpoch.decode _ _ H _ P) as [J N]. 
 pose proof (compute _ _ H _ _ _ _ _ _ A N) as Ind.
 destruct (controls _ _ _ _ J Ind) as [Q [G L]].
 pose proof (compute _ _ H _ _ _ _ _ _ C L) as K.
 pose proof (ExLoadMeta.array_shift _ _ H _ _ J Q) as S.
 assert (V:0<=ExLoadArray.item st (row st i)<2^185) by (apply Z.mod_pos_bound;lia).
 pose proof (compute _ _ H _ _ _ _ _ _ X S) as Raw.
 pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ M ltac:(lia) V K Raw (U _ _ _ T)) as Mid.
 pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ Y ltac:(lia) V G Mid (U _ _ _ F)) as Result.
 pose proof (ExLoadMux.write _ _ H _ _ _ (width_of _ _ _ Y) Result) as W.
 assert (B:PipelineDrobFlag.read st (NpcDeepStaTlbPins.destination (lane i))=StqWrite.cut (word st (id (outer (pins i)))) 177 1).
 { assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;reflexivity. }
 rewrite B,W. pose proof (ExLoadArray.fields _ J) as D. unfold ExLoadArray.layout in D.
 rewrite !andb_true_iff in D. destruct D as [[[[[[[[_ D] _] _] _] _] _] _] _].
 exact (ExLoadArray.field_value st _ _ _ _ 1 J D ltac:(lia) ltac:(lia)).
Qed.
Import NpcDeepLdWindow WbRobRetained.
Lemma agree init env s j n t m k l :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 WbRobGeneration.origin env s j n t m -> (S t<k<j)%nat -> (14<=l<18)%nat ->
 NpcDeepStaTlbLdGate.sent (fst(s k)) l ->
 pick (fst(s k)) 7 (NpcDeepStaTlbPins.rob (lane l))=Z.of_nat n ->
 PipelineDrobFlag.read (fst(s k)) (NpcDeepStaTlbPins.destination (lane l))=
 snd (LdOwnerOrigin.assigned (fst(s(S t))) m).
Proof.
 intros L B O T I V Id.
 pose proof (prefix _ _ _ _ (S k) L ltac:(lia)) as P.
 destruct (NpcDeepStaTlbLdLive.active _ _ _ _ _ P ltac:(intros a b C;apply B;lia) ltac:(lia) I V) as (Q&Wr&G).
 set (q:=row (fst(s k)) l) in *.
 assert (E:LdOwnerRead.index (fst(s k)) q=Z.of_nat n) by congruence.
 assert (Live:present s q k=true).
 { change (negb (NpcDeepLdKeep.state (fst(s k)) q=?0)=true). destruct G as [->| ->];reflexivity. }
 assert (Span:span s q k (S t)).
 {

 assert (Iso:NpcDeepLdIqUnique.isolated s j).
 { apply (NpcDeepLdIqActiveAge.reduce _ _ _ _ L B). apply NpcDeepLdIqRelease.reduce.
   exact (proj2 (NpcDeepLdIqReturn.maintained _ _ _ _ L B
     (PipelineJoint.sufficient _ _ _ _ L B (proj1 (PipelineCoverage.combined _ _ _ _ L B))))). }
 pose proof (NpcDeepLdIqActiveAge.maintained _ _ _ _ _ L B Iso Q) as Active.
 destruct (generation _ _ _ _ q k n L ltac:(lia) Q Active Live E) as (r&W&Live0&U).
 pose proof (proj2 (allocation _ _ _ _ _ _ _ (prefix _ _ _ _ k L ltac:(lia)) Q W E)) as Alloc.
 destruct (proj1 (proj1 (WbRobGeneration.packet _ _ _ _ _ _ _ L O))) as [_ [A R]].
 unfold WbRobOwner.allocated in A. pose proof (proj1 W) as V0.
 destruct (Nat.lt_trichotomy r (S t)) as [D|[->|D]];[|exact W|].
 - rewrite (U (S t) ltac:(lia)) in A. discriminate A.
 - rewrite (R r ltac:(lia)) in Alloc. discriminate Alloc.
 }
 pose proof (DutEdge.previous _ _ _ _ P) as M.
 destruct (ExLoadMux.frame _ _ _ _ M) as [d [H U]].
 rewrite (read _ _ _ H U I).
 apply (PipelineLoadGeneration.dispatch _ _ _ _ _ _ _ _ M Q (recent _ _ _ _ Span) E).
 destruct (proj1 (proj1 (WbRobGeneration.packet _ _ _ _ _ _ _ L O))) as [_ [A R]].
 split;[split;[lia|split;[exact A|intros r H0;apply R;lia]]|exact (proj2 O)].
Qed.
End PipelineDrobLoadFlag.
