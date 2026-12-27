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
Module ExLoadWitness.
Import ExLoadMux ExLoadResponse ExLoadObserver ExLoadOrigin.
Local Opaque ExLoadArray.item ExLoadArray.base branches.
Definition slot st (z:branch) := ExLoadQueue.address st (snd (snd (fst z))).
Definition pa st z := word st (ExLoadArray.base (slot st z) + 9) mod 2^32.
Definition width st z := HumaStore.width (word st (ExLoadArray.base (slot st z) + 4) mod 4).
Definition produced st q b (z:branch) :=
  let c := fst (fst z) in let s := snd (fst z) in
  In z branches /\ 0 <= slot st z < 64 /\
  q = word st (ExLoadArray.base (slot st z)+14) mod 128 /\
  flag st (id (ld c)) = true /\
  ExLoadValue.write st b 38 = pa st z /\ ExLoadValue.write st b 0 = width st z /\
  (word st (id (out (en c))) = 1 ->
   word st (id (out (data c))) = ExLoadQueue.response st (snd s)).
Lemma origin start env snapshots j q b :
  DutTrace.legal start env snapshots j ->
  let st := fst (snapshots j) in
  ExLoadLast.issued st q b -> exists z, produced st q b z.
Proof.
  intros L st [_ [p [V W]]].
  destruct (ExLoadOrigin.included _ _ _ _ _ V) as [x [N [G Q]]].
  destruct (pick_branch x p b N W) as [z [B K]].
  pose proof (zip st _ _ _ (ExLoadFinal.on_trace _ _ _ _ L) (ExLoadObserver.on_trace _ _ _ _ L)) as J.
  destruct (proj1 (Forall_forall _ _) J z B) as [S M].
  destruct K as [A [D [U [i [f [r [t E]]]]]]].
  cbn [fst snd] in A,U,E. rewrite W in U.
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (ExLoadOrigin.selected d st _ _ _ _ _ _ H E G) as Y.
  destruct M as [T [X [_ [P [_ F]]]]].
  exists z. split;[exact B|]. split;[exact T|]. split.
  - unfold ExLoadMask.target in Q. rewrite A in Q.
    change (word st (id (out (rob (fst (fst z))))) = q) in Q.
    destruct S as [(_ & _ & _ & _ & R & _) _].
    unfold ExLoadPackets.chosen,ExLoadPackets.route in R. rewrite Y in R. rewrite <- Q. refine (eq_trans R _).
    cbn beta iota. unfold number,part. rewrite D.
    cbn [pick key offset ReadZero.t]. rewrite X.
    pose proof (ExLoadArray.fields _ T) as Z. unfold ExLoadArray.layout in Z.
    rewrite !andb_true_iff in Z. destruct Z as [[[[[[[[Z _] _] _] _] _] _] _] _].
    exact (ExLoadArray.field_value _ _ _ _ _ 7 T Z ltac:(lia) ltac:(lia)).
  - split;[exact Y|]. split.
    + change (ExLoadWidth.paddr st (ExLoadTree.meta b) = pa st z). now rewrite U.
    + split.
      * change (ExLoadWidth.width st (ExLoadTree.meta b) = width st z). now rewrite U.
      * intro En. pose proof (proj2 (ExLoadFinal.activated _ _ _ S En)) as Val.
        unfold ExLoadFinal.response in Val. now rewrite Y in Val.
Qed.
Lemma previous start env snapshots j k :
  DutTrace.legal start env snapshots j -> (k<=j)%nat -> DutTrace.legal start env snapshots k.
Proof.
  revert k. induction j as [|j IH];intros k L K.
  - replace k with O by lia;exact L.
  - destruct (Nat.eq_dec k (S j)) as [->|N];[exact L|]. apply IH;[eapply DutEdge.previous;exact L|lia].
Qed.
Definition at_write (snapshots:nat->IFF) j i address bits :=
  let q := ExLoadRetire.robno (fst (snapshots j)) i in
  exists k b z, ExLoadLast.final snapshots j q k b /\
    produced (fst (snapshots k)) q b z /\
    pa (fst (snapshots k)) z = address /\ width (fst (snapshots k)) z = bits.
Theorem equivalent start env snapshots j i address op :
  DutTrace.legal start env snapshots j -> (0<j)%nat -> (i<8)%nat ->
  LoadHistory.loads op = true ->
  (ExLoadFields.read snapshots j i 38 32 = address /\
   ExLoadFields.read snapshots j i 0 6 = LoadHistory.bits op <->
   at_write snapshots j i address (LoadHistory.bits op)).
Proof.
  intros L J I A. rewrite (ExLoadLast.payload _ _ _ _ _ _ _ L J I A).
  unfold at_write. split.
  - intros [k [b [F [P W]]]].
    destruct (origin _ _ _ _ _ _ (previous _ _ _ _ k L (Nat.lt_le_incl _ _ (proj1 F))) (proj1 (proj2 F)))
      as [z Z]. exists k,b,z. split;[exact F|]. split;[exact Z|].
    destruct Z as (_ & _ & _ & _ & Y & X & _). now rewrite <- Y,<- X.
  - intros (k & b & z & F & (_ & _ & _ & _ & Y & X & _) & P & W).
    exists k,b. split;[exact F|]. now rewrite Y,X.
Qed.
End ExLoadWitness.
