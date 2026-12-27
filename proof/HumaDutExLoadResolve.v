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
From Huma Require Import HumaDutExLoadWitness.
Module ExLoadResolve.
Import ExLoadObserver ExLoadOrigin.
(* Identify the LDQ selector belonging to each report, by the observer
   output wire. The correspondence is checked against all four paths. *)
Definition index st r :=
  let k := id (ExLoadWidth.entry r) in
  if k =? 176942 then if flag st 94368 then word st 245616 else word st 282680
  else if k =? 176923 then if flag st 94366 then word st 245615 else word st 282700
  else if k =? 176904 then if flag st 94364 then word st 245614 else word st 282717
  else if flag st 94362 then word st 245613 else word st 282736.
Lemma mapped st : Forall (fun z =>
  index st (history (snd z)) = ExLoadQueue.address st (snd (snd (fst z)))) branches.
Proof. do 4 (apply Forall_cons;[reflexivity|]);constructor. Qed.
Local Opaque branches ExLoadOrder.stages ExLoadAudit.operations ExLoadArray.base.
Definition base st b := ExLoadArray.base (index st (ExLoadTree.meta b)).
Definition pa st b := word st (base st b + 9) mod 2^32.
Definition width st b := HumaStore.width (word st (base st b + 4) mod 4).
Lemma reported start env snapshots j q b :
  DutTrace.legal start env snapshots j ->
  let st := fst (snapshots j) in
  ExLoadLast.issued st q b ->
  ExLoadValue.write st b 38 = pa st b /\ ExLoadValue.write st b 0 = width st b.
Proof.
  intros L st [_ [p [V W]]].
  destruct (ExLoadOrigin.included _ _ _ _ _ V) as [x [N _]].
  destruct (pick_branch x p b N W) as [z [B K]].
  pose proof (zip st _ _ _ (ExLoadFinal.on_trace _ _ _ _ L) (ExLoadObserver.on_trace _ _ _ _ L)) as J.
  destruct (proj1 (Forall_forall _ _) J z B) as [_ (_ & _ & _ & P & _ & F)].
  destruct K as [_ [_ [U _]]]. cbn [snd] in U. rewrite W in U.
  change (ExLoadWidth.paddr st (ExLoadTree.meta b) = pa st b /\
    ExLoadWidth.width st (ExLoadTree.meta b) = width st b).
  unfold pa,width,base. rewrite U. pose proof (proj1 (Forall_forall _ _) (mapped st) _ B) as M. split.
  - refine (eq_trans P _). symmetry. exact (f_equal (fun q => word st (ExLoadArray.base q + 9) mod 2^32) M).
  - refine (eq_trans F _). symmetry. exact (f_equal (fun q => HumaStore.width (word st (ExLoadArray.base q + 4) mod 4)) M).
Qed.
Definition at_write (snapshots:nat->IFF) j i address bits :=
  let q := ExLoadRetire.robno (fst (snapshots j)) i in
  exists k b, ExLoadLast.final snapshots j q k b /\
    pa (fst (snapshots k)) b = address /\ width (fst (snapshots k)) b = bits.
Theorem equivalent start env snapshots j i address op :
  DutTrace.legal start env snapshots j -> (0<j)%nat -> (i<8)%nat ->
  LoadHistory.loads op = true ->
  (ExLoadFields.read snapshots j i 38 32 = address /\
   ExLoadFields.read snapshots j i 0 6 = LoadHistory.bits op <->
   at_write snapshots j i address (LoadHistory.bits op)).
Proof.
  intros L J I A. rewrite (ExLoadLast.payload _ _ _ _ _ _ _ L J I A).
  unfold at_write. split;intros (k & b & F & U);exists k,b;split;[exact F| |exact F|];
    destruct (reported _ _ _ _ _ _ (ExLoadWitness.previous _ _ _ _ k L
      (Nat.lt_le_incl _ _ (proj1 F))) (proj1 (proj2 F))) as [P W].
  - now rewrite <- P, <- W.
  - now rewrite P,W.
Qed.
End ExLoadResolve.
