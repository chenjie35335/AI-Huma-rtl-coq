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
From Huma Require Import HumaDutExLoadPort HumaDutExLoadMeta HumaDutStqWrite HumaDutMemReadyIssued.
From Huma Require Import HumaDutMemReadySeen HumaDutCsrIrq.
From Huma Require Import HumaDutMemReadySelector HumaDutMemReadyResolved.
Module MemReadyPayload.
Import ExLoadTree ExLoadAudit MemReadyReport MemReadySeen MemReadySelector.
Local Opaque ExLoadArray.item ExLoadArray.base ExLoadOrigin.branches ExLoadOrder.stages operations.
Definition field st b delta w := word st (ExLoadArray.base (slot st b)+delta) mod 2^w.
Definition good st b := available st (slot st b) && (field st b 8 1 =? 1) && negb (field st b 10 1 =? 1).
Theorem on_trace start env snapshots j q b :
  DutTrace.legal start env snapshots j ->
  let st:=fst (snapshots j) in
  ExLoadLast.issued st q b ->
  0<=slot st b<64 /\ field st b 14 7=q /\
  MemReadyFields.write st b 103=Z.b2z (good st b) /\
  MemReadyFields.write st b 102=field st b 13 1.
Proof.
  intros L st I. destruct (MemReadyIssued.issued _ _ _ _ _ _ L I) as [z [r [_ [_ [_ [Q [P E]]]]]]].
  fold st in Q,P,E.
  assert (J:bitSlice (word st (id (sense b))) 178 (178+7)=q).
  { pose proof (ExLoadArray.fields _ Q) as T. unfold ExLoadArray.layout in T.
    rewrite !andb_true_iff in T. destruct T as [[[[[[[[T _] _] _] _] _] _] _] _].
    rewrite E,(ExLoadArray.field_value _ _ _ _ _ 7 Q T ltac:(lia) ltac:(lia)). exact (eq_sym P). }
  destruct I as [_ [p [V W]]].
  destruct (ExLoadOrigin.included _ _ _ _ _ V) as [x [N [G I]]].
  pose proof (proj1 (Forall_forall _ _) MemReadySeen.routes p (in_combine_r _ _ _ _ N)) as M.
  unfold MemReadySeen.routed in M. rewrite W in M. destruct M as [a [A B]].
  unfold ExLoadMask.target in I. rewrite B in I. change (word st (id (index7 a))=q) in I.
  destruct (ExLoadMux.frame _ _ _ _ L) as [d [H U]].
  destruct (MemReadySelector.selected d st H b a A) as [D S].
  destruct A as [C [T [K _]]].
  pose proof (ExLoadMeta.access d st H _ _ K U D (proj2 (PhysicalPc.get _ _ H _ _ _ _ T))) as X.
  change (word st (id (sense b)) = ExLoadArray.item st (slot st b)) in X.
  pose proof (ExLoadArray.fields _ D) as Y. unfold ExLoadArray.layout in Y.
  rewrite !andb_true_iff in Y. destruct Y as [[[[[[[[ID F] _] _] _] _] PA] _] PF].
  split;[exact D|]. split.
  - rewrite X,(ExLoadArray.field_value _ _ _ _ _ 7 D ID ltac:(lia) ltac:(lia)) in J. exact J.
  - split.
    + change (word st (id (seen b))=Z.b2z (good st b)).
      rewrite (check d st H _ _ C),S,I,J,Z.eqb_refl,andb_true_r.
      unfold entry_bit,good,field. rewrite X.
      rewrite (ExLoadArray.field_value _ _ _ _ _ 1 D PA ltac:(lia) ltac:(lia)),
              (ExLoadArray.field_value _ _ _ _ _ 1 D PF ltac:(lia) ltac:(lia)). reflexivity.
    + change (bitSlice (word st (id (sense b))) 177 (177+1)=field st b 13 1).
      rewrite X. exact (ExLoadArray.field_value _ _ _ _ _ 1 D F ltac:(lia) ltac:(lia)).
Qed.
Definition source (s:nat->IFF) j i :=
  let st:=fst (s j) in let q:=ExLoadRetire.robno st i in
  exists k b, let old:=fst (s k) in
    ExLoadLast.final s j q k b /\ good old b=true /\ field old b 13 1=MemReady.rob_flag st i.
Lemma agree start env s j i :
  DutTrace.legal start env s j ->
  (MemReadyResolved.source s j i <-> source s j i).
Proof.
  intro L. unfold MemReadyResolved.source,source. split.
  - intros (k & b & z & r & F & E & V & Y).
    pose proof (ExLoadWitness.previous _ _ _ _ k L (Nat.lt_le_incl _ _ (proj1 F))) as P.
    destruct (Frame.at_edge _ _ _ _ P) as [d H].
    destruct (MemReadyIssued.value _ _ _ _ _ _ H E) as [A B].
    destruct (on_trace _ _ _ _ _ _ P (proj1 (proj2 F))) as [_ [_ [R C]]].
    rewrite R,V in A. exists k,b. split;[exact F|]. split.
    + destruct (good _ _);[reflexivity|discriminate].
    + congruence.
  - intros (k & b & F & V & Y).
    pose proof (ExLoadWitness.previous _ _ _ _ k L (Nat.lt_le_incl _ _ (proj1 F))) as P.
    destruct (MemReadyIssued.issued _ _ _ _ _ _ P (proj1 (proj2 F))) as [z [r E]].
    destruct (Frame.at_edge _ _ _ _ P) as [d H].
    destruct (MemReadyIssued.value _ _ _ _ _ _ H E) as [A B].
    destruct (on_trace _ _ _ _ _ _ P (proj1 (proj2 F))) as [_ [_ [R C]]].
    rewrite A,V in R. exists k,b,z,r. split;[exact F|]. split;[exact E|]. split.
    + destruct (MemReadyIssued.good _ _ _);[reflexivity|discriminate].
    + congruence.
Qed.
End MemReadyPayload.
