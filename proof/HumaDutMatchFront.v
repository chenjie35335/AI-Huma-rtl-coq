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
From Huma Require Import HumaDutMatchF2B HumaDutMatchF2BEdge HumaDutMatchF2BRead HumaDutMatchHold
  HumaDutMatchFtqLogic HumaDutLoadCore HumaDutStq HumaDutMatchFtqOrigin HumaDutMatchDiagJoint
  HumaDutMatchDiagTrace HumaDutMatchFtqRead.
Import MatchF2B MatchF2BEdge MatchF2BRead LoadLogic.
Module MatchFront.
(* Preserve the initial arbitrary contents of both the queue and the hold register.
   Reading a slot before its first write is not assumed impossible. *)
Inductive provenance := Prior (x:Z) | Sent (t:nat).
Definition cycle (snapshots:nat->IFF) j := fst (snapshots j).
Definition decode snapshots p :=
  match p with Prior x => x | Sent t => word (cycle snapshots t) 177195 end.
Fixpoint stored snapshots j q :=
  match j with
  | O => Prior (entry (cycle snapshots O) q)
  | S h => if writes (cycle snapshots h) q then Sent h else stored snapshots h q
  end.
Definition transfer snapshots j :=
  let st:=cycle snapshots j in
  if flag st 158769 then Sent j else stored snapshots j (head st).
Fixpoint allocation (env:nat->State) snapshots j :=
  if MatchHold.ready (cycle snapshots j) then transfer snapshots j else
  match j with
  | O => Prior (MatchHold.held (cycle snapshots O))
  | S h => if flag (env h) 2 then allocation env snapshots h else Prior 0
  end.
Definition source env snapshots j :=
  match allocation env snapshots j with Prior _ => None | Sent t => Some t end.
Lemma replay start env snapshots j q :
  DutTrace.legal start env snapshots j -> 0<=q<8 ->
  entry (cycle snapshots j) q = decode snapshots (stored snapshots j q).
Proof.
  intros L Q. induction j as [|j IH];[reflexivity|].
  specialize (IH (DutEdge.previous _ _ _ _ L)). unfold cycle in *.
  rewrite (edge _ _ _ _ _ L Q). cbn [stored]. unfold group,cycle.
  destruct (writes _ _);[reflexivity|exact IH].
Qed.
Lemma forward start env snapshots j :
  DutTrace.legal start env snapshots j ->
  MatchHold.front (cycle snapshots j) = decode snapshots (transfer snapshots j).
Proof.
  intro L. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
  destruct (read _ _ H U) as [Q R].
  unfold MatchHold.front,transfer,cycle. destruct (flag _ _);[reflexivity|].
  rewrite R. exact (replay _ _ _ _ _ L Q).
Qed.
Lemma replay_hold start env snapshots j :
  DutTrace.legal start env snapshots j ->
  MatchFtqBus.payload (cycle snapshots j) = decode snapshots (allocation env snapshots j).
Proof.
  intro L. induction j as [|j IH].
  - destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
    unfold cycle. rewrite (MatchHold.allocation _ _ H). cbn [allocation]. unfold cycle.
    destruct (MatchHold.ready _);[exact (forward _ _ _ _ L)|reflexivity].
  - destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
    unfold cycle. rewrite (MatchHold.allocation _ _ H). cbn [allocation]. unfold cycle.
    destruct (MatchHold.ready _);[exact (forward _ _ _ _ L)|].
    rewrite (MatchHold.edge _ _ _ _ L). destruct (flag _ _);[exact (IH (DutEdge.previous _ _ _ _ L))|reflexivity].
Qed.
Lemma prior snapshots j q k : stored snapshots j q = Sent k -> (k<j)%nat.
Proof.
  induction j;cbn [stored];[discriminate|]. destruct (writes _ _);[intro E;inversion E;lia|]. intro E. specialize (IHj E). lia.
Qed.
Lemma bound snapshots j k : transfer snapshots j=Sent k -> (k<=j)%nat.
Proof.
  unfold transfer. destruct (flag _ _);[intro E;inversion E;lia|].
  intro E. pose proof (prior _ _ _ _ E). lia.
Qed.
Lemma before env snapshots j k : allocation env snapshots j=Sent k -> (k<=j)%nat.
Proof.
  induction j;cbn [allocation];destruct (MatchHold.ready _);try apply bound;try discriminate.
  destruct (flag _ _);[|discriminate]. intro E. specialize (IHj E). lia.
Qed.
Theorem origin start env snapshots j k :
  DutTrace.legal start env snapshots j -> source env snapshots j=Some k ->
  (k<=j)%nat /\ MatchFtqBus.payload (fst (snapshots j)) = word (fst (snapshots k)) 177195.
Proof.
  intros L E. unfold source in E. pose proof (replay_hold _ _ _ _ L) as A.
  destruct (allocation env snapshots j) eqn:B;[discriminate|]. inversion E;subst.
  exact (conj (before _ _ _ _ B) A).
Qed.
Theorem selected start env snapshots j i h k :
  DutTrace.legal start env snapshots j ->
  MatchFtqOrigin.last_write snapshots j (MatchFtqRead.ftq (cycle snapshots j) i) h ->
  source env snapshots h=Some k ->
  (k<=h<j)%nat /\ MatchDiagJoint.selected snapshots j i = word (fst (snapshots k)) 177195.
Proof.
  intros L R E. unfold MatchDiagJoint.selected. unfold cycle in R.
  rewrite (MatchDiagTrace.latest _ _ _ _ R).
  assert (P:DutTrace.legal start env snapshots h).
  { destruct R as [T _]. clear E. induction j;[lia|].
    destruct (Nat.eq_dec h j);[subst;exact (DutEdge.previous _ _ _ _ L)|].
    apply IHj;[exact (DutEdge.previous _ _ _ _ L)|lia]. }
  destruct (origin _ _ _ _ _ P E) as [A B]. exact (conj (conj A (proj1 R)) B).
Qed.
End MatchFront.
