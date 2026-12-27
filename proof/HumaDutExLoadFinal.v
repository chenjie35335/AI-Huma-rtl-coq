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
From Huma Require Import HumaDutExLoadMux HumaDutExLoadPaths HumaDutExLoadResponse
  HumaDutExLoadPackets HumaDutExLoadQueue HumaDutExLoadSc.
Import ExLoadMux ExLoadResponse ExLoadPackets.
Module ExLoadFinal.
Definition sources := List.combine packets ExLoadQueue.lanes.
Definition response st c (s:packet*packet*ExLoadQueue.lane) :=
  if flag st (id (ld c)) then ExLoadQueue.response st (snd s)
  else if flag st (id (sc c)) then ExLoadSc.response st (snd (fst s)) else 0.
Definition checked st c s :=
  facts st c (fst s) /\ source st c (fst s) = response st c s.
Lemma collect st cs ps qs :
  Forall2 (facts st) cs ps ->
  Forall2 (fun q p => word st (id (reply p)) = ExLoadQueue.response st q) qs (map fst ps) ->
  Forall (fun p => word st (id (reply p)) = ExLoadSc.response st p) (map snd ps) ->
  Forall2 (checked st) cs (List.combine ps qs).
Proof.
  intro F. revert qs. induction F as [|c p cs ps B F IH];intros qs Q S;[constructor|].
  cbn [map] in Q,S. inversion Q;subst. inversion S;subst.
  constructor;[|apply IH;assumption].
  split;[exact B|]. unfold source,response,route. cbn [fst snd].
  destruct (flag st (id (ld c))), (flag st (id (sc c)));auto.
Qed.
Lemma activated st c s : checked st c s ->
  word st (id (out (en c))) = 1 ->
  flag st (id (valid c)) = true /\ word st (id (out (data c))) = response st c s.
Proof.
  intros [(_ & _ & _ & _ & _ & _ & E) R] G. rewrite <- R. exact (E G).
Qed.
Theorem on_trace start env snapshots j :
  DutTrace.legal start env snapshots j ->
  Forall2 (checked (fst (snapshots j))) ExLoadPaths.channels sources.
Proof.
  intro L. exact (collect _ _ _ _ (ExLoadPackets.on_trace _ _ _ _ L)
    (ExLoadQueue.on_trace _ _ _ _ L) (ExLoadSc.on_trace _ _ _ _ L)).
Qed.
End ExLoadFinal.
