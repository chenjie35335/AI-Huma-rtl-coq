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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtqView HumaDutMatchFtqLogic HumaDutMatchFtqMask
  HumaDutMatchFtqEdge HumaDutMatchFtqRead HumaDutMatchReplay HumaDutChecker HumaDutPriority
  HumaDutLoadCore HumaDutLoadDecode HumaDutStq.
Import MatchFtqView MatchFtqEdge MatchFtqRead MatchReplay.
Module MatchFtqOrigin.
Fixpoint history (snapshots:nat -> IFF) j q l :=
  match j with
  | O => leaf (at_cycle snapshots O) q l
  | S h =>
    let prev := at_cycle snapshots h in
    if writes prev q then incoming prev l else history snapshots h q l
  end.
Lemma replay start env snapshots j q l :
  DutTrace.legal start env snapshots j -> 0<=q<64 -> 0<=l<8 ->
  leaf (at_cycle snapshots j) q l = history snapshots j q l.
Proof.
  intros L Q N. induction j as [|j IH];[reflexivity|].
  specialize (IH (DutEdge.previous _ _ _ _ L)). unfold at_cycle in IH |- *.
  rewrite (edge _ _ _ _ _ _ L Q N),IH. reflexivity.
Qed.
Definition fetched snapshots j i :=
  let prev := at_cycle snapshots j in history snapshots j (ftq prev i) (lane prev i).
Definition source snapshots j i :=
  let st := at_cycle snapshots (S j) in
  (LoadLogic.flag st 206619 = true \/ LoadDecode.accepted st = true) ->
  dispatched snapshots j i = fetched snapshots j i.
Theorem reduction start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) prev i ->
  (PhysicalChecker.matching prev st i <-> source snapshots j i).
Proof.
  intros L prev st i E.
  pose proof (DutEdge.previous _ _ _ _ L) as P.
  destruct (Stq.on_trace _ _ _ _ P) as [d [H U]].
  pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
  destruct (read d prev i H U I) as [Q [N _]].
  unfold prev,st,i. rewrite (MatchJoint.reduction _ _ _ _ L E).
  unfold MatchJoint.common_origin,source,fetched,instruction,at_cycle.
  pose proof (replay _ _ _ _ _ _ P Q N) as R. unfold at_cycle,prev,i in R. cbv zeta. split;intros W T;[exact (eq_trans (W T) R)|exact (eq_trans (W T) (eq_sym R))].
Qed.
Definition last_write snapshots j q h :=
  (h<j)%nat /\ writes (at_cycle snapshots h) q = true /\
  forall m, (h<m<j)%nat -> writes (at_cycle snapshots m) q = false.
Lemma latest snapshots j q h l : last_write snapshots j q h ->
  history snapshots j q l = incoming (at_cycle snapshots h) l.
Proof.
  induction j as [|j IH];intros [A [B C]];[lia|].
  cbn [history]. destruct (Nat.eq_dec h j) as [->|D];[now rewrite B|].
  rewrite (C j ltac:(lia)). apply IH. split;[lia|]. split;[exact B|]. intros. apply C. lia.
Qed.
End MatchFtqOrigin.
