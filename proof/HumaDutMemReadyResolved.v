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
From Huma Require Import HumaDutExLoadMaskCore HumaDutExLoadTree HumaDutExLoadSteps HumaDutExLoadOrder
  HumaDutExLoadAudit HumaDutExLoadTimeline HumaDutExLoadLatest HumaDutExLoadLast
  HumaDutExLoadMux HumaDutExLoadPaths HumaDutExLoadResponse HumaDutExLoadPackets
  HumaDutExLoadFinal HumaDutExLoadQueue HumaDutExLoadObserver HumaDutExLoadWidth
  HumaDutExLoadArray HumaDutExLoadValue HumaStore.
From Huma Require Import HumaDutExLoadOrigin HumaDutExLoadFields HumaDutExLoadRetire HumaDutLoadHistory.
From Huma Require Import HumaDutMemReady HumaDutMemReadyFields HumaDutMemReadyLatest
  HumaDutMemReadyLoad HumaDutExLoadWitness HumaDutStq HumaDutContNextHistory.
From Huma Require Import HumaDutMemReadyReport HumaDutExLoadRob.
From Huma Require Import HumaDutMemReadyLatches HumaDutMemReadyIssued HumaDutMemReadyEnhanced
  HumaDutMemReadyDone HumaDutMemReadyPermit HumaDutMemReadyHistory HumaDutContNextGate HumaDutStqProtocol HumaDutLdEnable.
Module MemReadyResolved.
Import MemReadyIssued.
Local Opaque ExLoadArray.item ExLoadArray.base ExLoadOrigin.branches ExLoadOrder.stages ExLoadAudit.operations.
Definition source (s:nat->IFF) j i :=
  let st:=fst (s j) in let q:=ExLoadRetire.robno st i in
  exists k b z r, let old:=fst (s k) in
    ExLoadLast.final s j q k b /\ evidence old q b z r /\
    good old z r=true /\ sample old z 13=MemReady.rob_flag st i.
Lemma values start env s j q k b z r :
  DutTrace.legal start env s j -> ExLoadLast.final s j q k b ->
  evidence (fst (s k)) q b z r ->
  MemReadyLatest.replay s q 103 1 j = Z.b2z (good (fst (s k)) z r) /\
  MemReadyLatest.replay s q 102 1 j = sample (fst (s k)) z 13.
Proof.
  intros L F E. destruct (Frame.at_edge _ _ _ _
    (ExLoadWitness.previous _ _ _ _ k L (Nat.lt_le_incl _ _ (proj1 F)))) as [d H].
  rewrite (MemReadyLatest.exact_value _ _ _ _ _ 103 1 F),
          (MemReadyLatest.exact_value _ _ _ _ _ 102 1 F).
  exact (value d _ _ _ _ _ H E).
Qed.
Lemma load start env s j i :
  DutTrace.legal start env s j -> (i<8)%nat ->
  let st:=fst (s j) in ContGate.rst st=true ->
  (MemReadyLoad.ready st i <-> source s j i).
Proof.
  intros L I st R.
  assert (J:(0<j)%nat).
  { destruct j;[unfold st in R;now rewrite (ContHistory.reset_initial _ _ _ L) in R|lia]. }
  destruct (ExLoadRetire.on_trace _ _ _ _ _ L I) as [Q _]. fold st in Q.
  pose proof (ExLoadRob.fields _ Q) as T. unfold ExLoadRob.layout in T.
  rewrite !andb_true_iff in T. destruct T as [[_ A] B].
  destruct (MemReadyLatches.certified _ Q) as [P V].
  pose proof (MemReadyLatest.tracks _ _ _ _ _ _ 103 L Q ltac:(unfold MemReadyFields.supported;auto) B P) as G.
  pose proof (MemReadyLatest.tracks _ _ _ _ _ _ 102 L Q ltac:(unfold MemReadyFields.supported;auto) A V) as F.
  unfold MemReadyLoad.ready,source. fold st in G,F |- *. rewrite G,F. split.
  - intros [X Y]. destruct (MemReadyLatest.exists_write _ _ _ _ (ExLoadRetire.robno st i) L J ltac:(rewrite X;lia)) as [k [b W]].
    destruct (issued _ _ _ _ _ _ (ExLoadWitness.previous _ _ _ _ k L (Nat.lt_le_incl _ _ (proj1 W)))
      (proj1 (proj2 W))) as [z [r E]].
    exists k,b,z,r. split;[exact W|]. split;[exact E|].
    destruct (values _ _ _ _ _ _ _ _ _ L W E) as [M N].
    rewrite M in X. rewrite N in Y. split;[destruct (good _ _ _);[reflexivity|discriminate]|exact Y].
  - intros (k & b & z & r & W & E & X & Y).
    destruct (values _ _ _ _ _ _ _ _ _ L W E) as [M N]. rewrite M,N,X,Y. split;reflexivity.
Qed.
Definition slot (s:nat->IFF) j i :=
  let st:=fst (s j) in
  ContGate.rst st=true -> MemReadyDone.completed st i ->
  (StqProtocol.committing st i=true -> MemReadyPermit.accepted s j i ->
   MemReadyPermit.ready s j i) /\
  (LdEnable.valid st i=true -> source s j i).
Theorem on_trace start env s j :
  DutTrace.legal start env s j ->
  let st:=fst (s j) in
  (forall u, (u<16)%nat -> DutTrace.guarded st (MemReady.port u)) <->
  (forall i, (i<8)%nat -> slot s j i).
Proof.
  intros L st. unfold st. rewrite (MemReadyEnhanced.on_trace _ _ _ _ L).
  split;intros A i I R C;destruct (A i I R C) as [P K];split;[exact P| |exact P|];intro T.
  - apply (proj1 (load _ _ _ _ _ L I R)).
    apply (proj2 (MemReadyHistory.from_history _ _ _ _ _ L I R)). exact (K T).
  - apply (proj1 (MemReadyHistory.from_history _ _ _ _ _ L I R)).
    apply (proj2 (load _ _ _ _ _ L I R)). exact (K T).
Qed.
End MemReadyResolved.
