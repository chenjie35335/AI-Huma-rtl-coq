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

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneGrant HumaDutRobDoneExecute HumaDutRobDoneIssue
 HumaDutRobDoneIssueData HumaDutRobDoneRecovery HumaDutRobDoneRedirect HumaDutRobDoneSurvival
 HumaDutRobDoneOrigin HumaDutRobDoneHistory HumaDutRobDoneCapacity HumaDutRobDoneOccupancy
 HumaDutRobDonePhysical HumaDutRobDoneProgress HumaDutRobDoneIndex HumaDutRobDoneCursor
 HumaDutRobDoneStep HumaDutWbRobRetained HumaDutRetire.
Module RobLaunch.
Import RobExecute RobRecover RobOccupancy.
Lemma launch d st l : observed d st -> flag st (issued l)=true -> flag st 89879=false.
Proof.
  intro H.
  pose proof (RobGrant.logical_not _ _ H 53168 288 67 89879 _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto))) as N.
  destruct l.
  - pose proof (CsrIrq.land _ _ H 53169 505 452 53168 32712 _ _ ltac:(vm_compute;reflexivity)
      N (tap_bit _ _ H 32712 504 478 ltac:(vm_compute;auto))) as A.
    pose proof (CsrIrq.land _ _ H 53174 508 450 53169 53173 _ _ ltac:(vm_compute;reflexivity)
      A (tap_bit _ _ H 53173 338 156 ltac:(vm_compute;auto))) as D.
    pose proof (CsrIrq.land _ _ H 53176 510 1137 53174 53175 _ _ ltac:(vm_compute;reflexivity)
      D (tap_bit _ _ H 53175 324 38 ltac:(vm_compute;auto))) as P.
    unfold issued. rewrite (ReadRoute.bit_value _ _ _ _ P),!andb_true_iff,negb_true_iff. tauto.
  - pose proof (CsrIrq.land _ _ H 53146 505 418 53168 32622 _ _ ltac:(vm_compute;reflexivity)
      N (tap_bit _ _ H 32622 504 477 ltac:(vm_compute;auto))) as A.
    pose proof (CsrIrq.land _ _ H 53152 508 416 53146 53150 _ _ ltac:(vm_compute;reflexivity)
      A (tap_bit _ _ H 53150 307 203 ltac:(vm_compute;auto))) as D.
    pose proof (CsrIrq.land _ _ H 53154 510 1071 53152 53153 _ _ ltac:(vm_compute;reflexivity)
      D (tap_bit _ _ H 53153 296 903 ltac:(vm_compute;auto))) as P.
    unfold issued. rewrite (ReadRoute.bit_value _ _ _ _ P),!andb_true_iff,negb_true_iff. tauto.
Qed.
Definition launched st mid l :=
  flag st (issued l)=true /\ candidate mid l=true /\
  flag st 89879=false /\ flag mid 89879=false.
Theorem source start env snapshots t :
  DutTrace.legal start env snapshots (S (S t)) ->
  let st:=fst (snapshots t) in let mid:=fst (snapshots (S t)) in
  let next:=fst (snapshots (S (S t))) in repair next ->
  DutTrace.signal (env t) reset_n_id 1 1 /\ DutTrace.signal (env (S t)) reset_n_id 1 1 /\
  exists l, launched st mid l /\ redirect next=RobIssueData.source st l.
Proof.
  intros L st mid next Y.
  pose proof (DutEdge.previous _ _ _ _ L) as T.
  destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ T)) as [d H].
  destruct (RobRedirect.edge _ _ _ _ L Y) as [R [F [[A E]|[A E]]]].
  - destruct (RobIssue.provenance _ _ _ _ false T A) as [D [I X]].
    split; [exact D|]. split; [exact R|]. exists false.
    split; [exact (conj I (conj A (conj (launch d st _ H I) F)))|exact (eq_trans E X)].
  - destruct (RobIssue.provenance _ _ _ _ true T A) as [D [I X]].
    split; [exact D|]. split; [exact R|]. exists true.
    split; [exact (conj I (conj A (conj (launch d st _ H I) F)))|exact (eq_trans E X)].
Qed.
(* A local age condition at execution. On both in-flight cycles the
   branch must be in the surviving part of the ROB. Nonzero pend_mask
   rules out an early retirement without a separate count comparison. *)
Definition retained st x y :=
  (RobIndex.phy_pending st (Z.to_nat x) <> 0 \/ used st<=y) /\
  (flag st 57664=true -> y<=offset st).
Definition fresh st mid l :=
  let x:=RobIssueData.source st l in
  exists y, 0<=y<Done.count st /\ RobProgress.address st y=x /\
    retained st x y /\ retained mid x (y-used st).
Definition contract env (snapshots:nat->IFF) j :=
  forall t l, (S (S t)<j)%nat ->
    DutTrace.signal (env t) reset_n_id 1 1 ->
    DutTrace.signal (env (S t)) reset_n_id 1 1 ->
    launched (fst (snapshots t)) (fst (snapshots (S t))) l ->
    fresh (fst (snapshots t)) (fst (snapshots (S t))) l.
Lemma live_feedback start env snapshots t l :
  DutTrace.legal start env snapshots (S t) ->
  DutTrace.signal (env t) reset_n_id 1 1 ->
  DutTrace.signal (env (S t)) reset_n_id 1 1 ->
  let st:=fst (snapshots t) in let mid:=fst (snapshots (S t)) in
  launched st mid l -> fresh st mid l -> RobSurvival.current mid (RobIssueData.source st l).
Proof.
  intros L R S st mid [_ [_ [F _]]] [y [Y [E [[P G] D]]]].
  pose proof (DutEdge.previous _ _ _ _ L) as T.
  assert (V:RobCapacity.valid st /\ RobCapacity.bounded st).
  { destruct t as [|t].
    - destruct T as (m & ins & outs & rows & _ & _ & _ & _ & _ & Z & _).
      discriminate (Retire.unique _ _ _ _ _ R Z).
    - exact (RobCapacity.on_trace _ _ _ _ T). }
  destruct (Frame.at_edge _ _ _ _ T) as [d H].
  assert (U:used st<=y).
  { destruct P as [P|P];[|exact P]. apply (RobSurvival.not_retired _ _ _ _ _ L R S F (proj1 Y)).
    fold st. now rewrite E. }
  pose proof (proj1 (RobHeadStep.on_trace _ _ _ _ true L R)) as M.
  change (RobCursor.head mid=RobHeadStep.update st) in M.
  unfold RobHeadStep.update in M. rewrite F in M.
  exists (y-used st). split.
  - pose proof (RobOccupancy.on_trace _ _ _ _ true L R) as N.
    change (Done.count mid=RobOccupancy.update st) in N.
    rewrite N,(proj1 (RobCapacity.step d st H (proj1 V))).
    unfold RobCapacity.next_count. rewrite F. destruct (flag st 57664) eqn:Q.
    + rewrite (kept d st H). specialize (G eq_refl). unfold RobCapacity.bounded in V. lia.
    + unfold RobCapacity.bounded in V. lia.
  - split;[|exact D]. rewrite (RobOrigin.move _ _ _ M).
    replace (used st+(y-used st)) with y by lia. exact E.
Qed.
Theorem redirects start env snapshots j :
  DutTrace.legal start env snapshots j -> contract env snapshots j ->
  RobHistory.redirects env snapshots j.
Proof.
  intros L B [|[|t]] I S F.
  - destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & Z & _).
    discriminate (Retire.unique _ _ _ _ _ S Z).
  - pose proof (WbRobRetained.prefix _ _ _ _ 1 L ltac:(lia)) as T.
    pose proof (proj1 (RobRedirect.edge _ _ _ _ T F)) as R.
    destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & Z & _).
    discriminate (Retire.unique _ _ _ _ _ R Z).
  - pose proof (WbRobRetained.prefix _ _ _ _ (Datatypes.S (Datatypes.S t)) L ltac:(lia)) as T.
    destruct (source _ _ _ _ T F) as [R [Y [l [A E]]]].
    apply (RobSurvival.survives _ _ _ _ T Y S (proj2 (proj2 (proj2 A)))).
    rewrite E. exact (live_feedback _ _ _ _ _ (DutEdge.previous _ _ _ _ T) R Y A (B t l I R Y A)).
Qed.
Theorem event start env snapshots j i :
  DutTrace.legal start env snapshots (S j) ->
  let st:=fst (snapshots j) in Priority.event (env j) (env (S j)) st i ->
  contract env snapshots j ->
  forall k, (k<=i)%nat -> RobHistory.sourced env snapshots j (RobPhysical.index st k).
Proof.
  intros L st V B. exact (RobHistory.event_source _ _ _ _ _ L V
    (redirects _ _ _ _ (DutEdge.previous _ _ _ _ L) B)).
Qed.
End RobLaunch.
