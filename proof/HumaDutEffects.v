From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank0
  HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutEdgeRetire HumaDutCapture HumaDutCapture0 HumaDutCapture1 HumaDutCapture2
  HumaDutCapture3 HumaDutWb HumaDutWbSelect HumaDutStoreTrace HumaDutPc
  HumaDutCsrTrace HumaDutCsrEvent HumaStore LatestVisibleWrite.
From Huma Require Import HumaDutPriority HumaDutCommit HumaDutEdge HumaDutFrame
  HumaDutStoreDecode HumaDutStoreDecodeData HumaDutLoadAddress.
Import Bus Capture.
Module Effects.
Inductive stores (prev st:State) (i:nat) : Prop :=
| Write wb p earlier q r flag newer ds older data f :
    prefix_ok wb p earlier = true ->
    q = cursor p earlier -> wb q = true ->
    replay 0 (data_step q r flag) (newer ++ ds :: older) data ->
    Forall (fun cycle => sd_port q r flag cycle = None) newer ->
    sd_port q r flag ds = Some (StoreDecodeData.rs2 st) ->
    aligned f (LoadAddress.address st mod 4) ->
    prior prev i st_en st_en_in =
      Z.b2z (store_valid wb p earlier (Lane true 6 0 q) false false false false) ->
    StoreDecode.enabled st = true ->
    prior prev i st_width st_width_in = HumaStore.width f ->
    StoreDecode.size st = 8 * 2^f ->
    prior prev i st_addr st_addr_in = LoadAddress.address st ->
    prior prev i st_data st_data_in = data ->
    stores prev st i
| NoWrite wb p earlier l flush sup sc pass :
    (flush = true \/ is_store l = false) ->
    prior prev i st_en st_en_in = Z.b2z (store_valid wb p earlier l flush sup sc pass) ->
    StoreDecode.enabled st = false ->
    stores prev st i.
Lemma store_path start env snapshots k i prev :
  DutTrace.legal start env snapshots k ->
  let st := fst (snapshots k) in
  PhysicalGuard.active st -> stores prev st i -> Priority.stores prev st i.
Proof.
  intros L st A S. destruct (StoreDecode.trace _ _ _ _ L A) as [E V].
  fold st in E,V.
  destruct S as [wb p earlier q r flag newer ds older data f P Q R Y U D B En On W F Addr Dat
                |wb p earlier l flush sup sc pass Off En N].
  - destruct (V On) as [X Z].
    pose proof (StoreDecodeData.trace _ _ _ _ L A On) as T. fold st in T.
    unfold StoreDecodeData.candidate in T. rewrite F in T. rewrite On in E.
    refine (Priority.Write prev st i _ _ _ _ _ _ _ _ _ _ _ _ _ P Q R Y U D B En E W _ Addr X Dat T).
    exists (StoreDecode.size st). split;[exact Z|].
    rewrite Z.mod_small by apply StoreDecode.width_range. exact F.
  - rewrite N in E. exact (Priority.NoWrite prev st i _ _ _ _ _ _ _ _ Off En E).
Qed.
Definition events prev st :=
  exists code sync, DutTrace.signal st 208710 4 code /\
    DutTrace.signal st 99521 1 (Z.b2z sync) /\
    DutTrace.signal prev 89897 1 (Z.b2z (PhysicalEvent.raised code || sync)) /\
    DutTrace.signal prev 58447 1 (Z.b2z (PhysicalEvent.raised code)).
Lemma event_path start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  events (fst (snapshots j)) (fst (snapshots (S j))) ->
  PhysicalEvent.sources (fst (snapshots (S j))).
Proof.
  intros L (c & s & C & S0 & [B T] & [Q R]).
  destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  exists c,s. split;[exact C|]. split;[exact S0|]. split.
  - split;[exact B|]. rewrite (EdgeRetire.capture _ _ _ 232765 1 89897 846 799 288 72
      H U ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)). exact T.
  - split;[exact Q|]. rewrite (EdgeRetire.capture _ _ _ 232766 1 58447 846 800 118 381
      H U ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)). exact R.
Qed.
Definition contract prev st i :=
  Commit.writes prev st i /\ Commit.loads prev st i /\ stores prev st i /\
  Priority.flow prev st i /\ events prev st /\ PhysicalCsr.supported st /\ PhysicalCsr.updates st i.
Theorem step start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  (Priority.event (env j) (env (S j)) prev i -> contract prev st i) ->
  forall n, (17<=n<=61 \/ 67<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof.
  intros L st prev i Q. apply (Commit.step _ _ _ _ L). intro E.
  destruct (Q E) as (W & R & S0 & F & T & U).
  pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as A.
  exact (conj W (conj R (conj (store_path _ _ _ _ _ _ L A S0)
    (conj F (conj (event_path _ _ _ _ L T) U))))).
Qed.
End Effects.
Print Assumptions Effects.step.
