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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
Import StateNextPlan StateNextStep.
Module StateNextHistory.
Definition physical st p := word st (id (PrfPort.tag p)).
Definition lookup st p := PrfBank.architectural st (physical st p).
Definition selected prev r i :=
  if Dest.write prev i && (Dest.dest prev i mod 32 =? r)
  then Some (PrfUpdate.result prev i) else None.
Definition mismatch prev st p r :=
  latest (selected prev r) (fun x => x) (lookup prev p) (newest 8) <>
    PrfUpdate.read prev (physical st p).

Lemma contents_at start env snapshots j p :
  DutTrace.legal start env snapshots j ->
  atwidth (PrfPort.tag p) 7 -> PrfPort.wired p ->
  let st := fst (snapshots j) in
  word st (id (PrfPort.data p)) = lookup st p.
Proof.
  intros L Q W st. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [A B]]].
  assert (R : routed d st).
  { intros k page n T. unfold input_at in T.
    destruct (row_at inputs page n) as [[h w b addr e]|] eqn:E; [|contradiction].
    destruct addr; [contradiction|]. change (h=k) in T. subst k.
    destruct (B _ _ _ E) as [v [_ X]]. eexists. exact (eq_trans (A _ _ _ E) X). }
  destruct (typed _ _ H _ _ _ _ Q) as [D [v [Bound S0]]].
  fold st in S0. unfold lookup,physical. unfold word at 2. rewrite S0.
  exact (PrfPort.access d st H p v W R Bound (eq_trans D S0)).
Qed.

Lemma reset_prf start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  DutTrace.signal (env j) reset_n_id 1 0 ->
  forall a, PrfBank.architectural (fst (snapshots (S j))) a = 0.
Proof.
  intros L [_ Off] a. destruct (DutEdge.at_edge _ _ _ _ L) as [e [J U]].
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [A B]]].
  assert (Z0 : rd d (fst (snapshots j)) 2 = value 1 0)
    by exact (eq_trans (A _ _ _ Retire.reset_row) Off).
  unfold PrfBank.architectural, PrfBank.read. destruct (a=?0);[reflexivity|].
  rewrite PrfUpdate.layout.
  assert (Zero : Forall (fun x => x=0)
     (map (PrfEdge.old (fst (snapshots (S j)))) PrfUpdate.rows)).
  { rewrite Forall_forall. intros x X. apply in_map_iff in X as [r [<- I]].
    exact (PrfHistory.reset d e _ _ r H J U Z0 (proj1 (Forall_forall _ _) PrfUpdate.checked _ I)). }
  generalize (Z.to_nat a) as n.
  induction Zero as [|x l E _ IH]; intros [|n]; [reflexivity|reflexivity|exact E|exact (IH n)].
Qed.

Lemma reset_replay start env snapshots j r n :
  DutTrace.legal start env snapshots (S j) ->
  DutTrace.signal (env j) reset_n_id 1 0 -> (n<=8)%nat ->
  replay (fst (snapshots (S j))) r 0 n = 0.
Proof.
  intros L [_ Off]. induction n as [|i IH];[reflexivity|]. intro B.
  unfold replay,event. cbn [newest latest]. destruct (_ && _); [|apply IH;lia].
  rewrite (Prf.capture _ _ _ _ i L ltac:(lia)). unfold word at 1. now rewrite Off.
Qed.

Lemma retire_replay start env snapshots j r n old :
  DutTrace.legal start env snapshots (S j) ->
  DutTrace.signal (env j) reset_n_id 1 1 -> (n<=8)%nat ->
  replay (fst (snapshots (S j))) r old n =
  latest (selected (fst (snapshots j)) r) (fun x=>x) old (newest n).
Proof.
  intros L Run. induction n as [|i IH];[reflexivity|]. intro B.
  destruct (DestTrace.on_trace _ _ _ _ i (DutEdge.previous _ _ _ _ L) Run ltac:(lia)) as [D W].
  specialize (IH ltac:(lia)). unfold replay in *.
  cbn [newest latest]. rewrite IH. unfold event at 1. unfold selected.
  rewrite (Capture.previous _ _ _ _ _ _ i L wen_ff),
    (Capture.previous _ _ _ _ _ _ i L rd_addr_ff), D,W.
  rewrite (Prf.on_trace _ _ _ _ i L Run ltac:(lia)), (PrfUpdate.on_trace _ _ _ _ L Run i).
  destruct (Dest.write (fst (snapshots j)) i); reflexivity.
Qed.

Lemma live_prf start env snapshots j a :
  DutTrace.legal start env snapshots (S j) ->
  DutTrace.signal (env j) reset_n_id 1 1 ->
  PrfBank.architectural (fst (snapshots (S j))) a = PrfUpdate.read (fst (snapshots j)) a.
Proof.
  intros L R. unfold PrfBank.architectural,PrfBank.read,PrfUpdate.read.
  rewrite (PrfUpdate.contents _ _ (PrfEdge.running _ _ _ _ L R)). reflexivity.
Qed.

Lemma equiv start env snapshots j p c :
  DutTrace.legal start env snapshots (S j) -> StateNextPlan.valid p ->
  0 < regno p < 32 -> id (current p) = id (PrfPort.data c) ->
  atwidth (PrfPort.tag c) 7 -> PrfPort.wired c ->
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  (word st (id (after p)) <> word st (id (current p)) <->
   (DutTrace.signal (env j) reset_n_id 1 1 /\ mismatch prev st c (regno p))).
Proof.
  intros L P K D W T. cbv zeta.
  pose proof (DutEdge.previous _ _ _ _ L) as L0.
  rewrite (captured _ _ _ _ _ L P K). unfold base.
  rewrite D,(contents_at _ _ _ _ c L W T),(contents_at _ _ _ _ c L0 W T).
  destruct (DutInput.at_edge _ _ _ _ L0) as [d [H [A B]]].
  destruct (B _ _ _ Retire.reset_row) as [z [Z V]]. destruct (bool1 z Z) as [b ->].
  assert (R : DutTrace.signal (env j) reset_n_id 1 (Z.b2z b)) by exact (conj Z V).
  change (sfind reset_n_id (env j) = value 1 (Z.b2z b)) in V.
  unfold word. rewrite V. destruct b.
  - rewrite (retire_replay _ _ _ _ _ _ _ L R (Nat.le_refl 8)).
    unfold lookup. rewrite (live_prf _ _ _ _ _ L R).
    split;[intro E;exact (conj R E)|intros [_ E];exact E].
  - unfold lookup. rewrite (reset_prf _ _ _ _ L R).
    split.
    + intro E. exfalso. apply E. exact (reset_replay _ _ _ _ _ _ L R (Nat.le_refl 8)).
    + intros [Run _]. discriminate (Retire.unique _ _ _ _ _ R Run).
Qed.
End StateNextHistory.
