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
Module MemReadyIssued.
Import ExLoadTree ExLoadAudit ExLoadOrigin ExLoadWitness MemReadyReport.
Local Opaque ExLoadArray.item ExLoadArray.base branches ExLoadOrder.stages operations.
Definition sample st z delta := word st (ExLoadArray.base (ExLoadWitness.slot st z)+delta) mod 2.
Definition good st z r := mask st r && (sample st z 8 =? 1) && negb (sample st z 10 =? 1).
Definition evidence st q b z r :=
  cert b r /\ word st (id (index7 r))=q /\
  In z branches /\ 0<=ExLoadWitness.slot st z<64 /\
  q = word st (ExLoadArray.base (ExLoadWitness.slot st z)+14) mod 128 /\
  word st (id (sense b)) = ExLoadArray.item st (ExLoadWitness.slot st z).
Lemma issued start env snapshots j q b :
  DutTrace.legal start env snapshots j ->
  let st := fst (snapshots j) in
  ExLoadLast.issued st q b -> exists z r, evidence st q b z r.
Proof.
  intros L st [_ [p [V W]]].
  destruct (ExLoadOrigin.included _ _ _ _ _ V) as [x [N [G Q]]].
  pose proof (proj1 (Forall_forall _ _) routes p (in_combine_r _ _ _ _ N)) as M0.
  unfold routed_op in M0. rewrite W in M0. destruct M0 as [a [P0 F0]].
  destruct (pick_branch x p b N W) as [z [B K]].
  pose proof (zip st _ _ _ (ExLoadFinal.on_trace _ _ _ _ L) (ExLoadObserver.on_trace _ _ _ _ L)) as J.
  destruct (proj1 (Forall_forall _ _) J z B) as [S M].
  destruct K as [A [D [U [i [f [r [t E]]]]]]].
  cbn [fst snd] in A,U,E. rewrite W in U.
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (ExLoadOrigin.selected d st _ _ _ _ _ _ H E G) as Y.
  destruct M as [T [X [O _]]].
  exists z,a. split;[exact P0|]. split.
  - unfold ExLoadMask.target in Q. rewrite F0 in Q. exact Q.
  - split;[exact B|]. split;[exact T|]. split.
    + unfold ExLoadMask.target in Q. rewrite A in Q.
      change (word st (id (ExLoadMux.out (ExLoadMux.rob (fst (fst z))))) = q) in Q.
      destruct S as [(_ & _ & _ & _ & R & _) _].
      unfold ExLoadPackets.chosen,ExLoadPackets.route in R. rewrite Y in R. rewrite <- Q. refine (eq_trans R _).
      cbn beta iota. unfold ExLoadResponse.number,ExLoadResponse.part. rewrite D.
      cbn [pick key offset ReadZero.t]. rewrite X.
      pose proof (ExLoadArray.fields _ T) as Z. unfold ExLoadArray.layout in Z.
      rewrite !andb_true_iff in Z. destruct Z as [[[[[[[[Z _] _] _] _] _] _] _] _].
      exact (ExLoadArray.field_value _ _ _ _ _ 7 T Z ltac:(lia) ltac:(lia)).
    + unfold sense. rewrite U. exact O.
Qed.
Lemma value d st q b z r : observed d st -> evidence st q b z r ->
  MemReadyFields.write st b 103 = Z.b2z (good st z r) /\
  MemReadyFields.write st b 102 = sample st z 13.
Proof.
  intros H (T & R & _ & Q & M & X).
  pose proof (ExLoadArray.fields _ Q) as Z. unfold ExLoadArray.layout in Z.
  rewrite !andb_true_iff in Z. destruct Z as [[[[[[[[J F] _] _] _] _] P] _] A].
  split.
  - change (word st (id (seen b)) = Z.b2z (good st z r)).
    rewrite (check d st H _ _ T). unfold entry_bit,good,sample. rewrite X,R.
    rewrite (ExLoadArray.field_value _ _ _ _ _ 7 Q J ltac:(lia) ltac:(lia)),
            (ExLoadArray.field_value _ _ _ _ _ 1 Q P ltac:(lia) ltac:(lia)),
            (ExLoadArray.field_value _ _ _ _ _ 1 Q A ltac:(lia) ltac:(lia)).
    rewrite M,Z.eqb_refl,andb_true_r. reflexivity.
  - change (bitSlice (word st (id (sense b))) 177 (177+1)=sample st z 13).
    rewrite X. exact (ExLoadArray.field_value _ _ _ _ _ 1 Q F ltac:(lia) ltac:(lia)).
Qed.
End MemReadyIssued.
