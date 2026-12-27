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
From Huma Require Import HumaDutRobDoneCursor HumaDutRobDoneRecovery HumaDutRobDoneWinner HumaDutRobDoneRedirect
 HumaDutRobDoneOrigin HumaDutRobDoneHistory HumaDutRobDoneCapacity HumaDutRobDoneOccupancy
 HumaDutRobDonePhysical HumaDutRobDoneProgress HumaDutRobDoneSpan HumaDutRobDoneIndex
 HumaDutRobDoneStep HumaDutWbRobRetained HumaDutRetire.
Module RobSurvival.
Import RobRecover RobOccupancy.
(* A branch feedback packet refers to a live slot. It may still be
   pending in its ROB entry. Other evidence that it lies beyond this
   cycle's retiring prefix also suffices. On a simultaneous older
   recovery, the packet must be in the surviving prefix. *)
Definition current st x :=
  exists y, 0<=y<Done.count st /\ RobProgress.address st y=x /\
    (RobIndex.phy_pending st (Z.to_nat x) <> 0 \/ used st <= y) /\
    (flag st 57664=true -> y<=offset st).
Definition valid_feedback st :=
  (RobWinner.a st=true -> current st (word st 236636)) /\
  (RobWinner.b st=true -> current st (word st 236665)).
Definition branch_contract env (snapshots:nat->IFF) j :=
  forall t, (S t<j)%nat ->
    DutTrace.signal (env t) reset_n_id 1 1 ->
    DutTrace.signal (env (S t)) reset_n_id 1 1 ->
    flag (fst (snapshots t)) 89879=false -> valid_feedback (fst (snapshots t)).
Lemma no_interrupt d st : observed d st -> flag st 89879 = false -> CsrIrq.taken st=false.
Proof.
  intros H F.
  pose proof (proj1 (CsrIrq.actual d st H)) as A.
  pose proof (tap_bit _ _ H 58453 279 522 ltac:(vm_compute;auto)) as G.
  pose proof (CsrIrq.lor _ _ H 58454 286 41 58447 58453 _ _ ltac:(vm_compute;reflexivity) A G) as U.
  pose proof (CsrIrq.lor _ _ H 89878 269 585 89876 58447 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 89876 268 463 ltac:(vm_compute;auto)) A) as W.
  pose proof (CsrIrq.land _ _ H 89879 287 110 58454 89878 _ _ ltac:(vm_compute;reflexivity) U W) as R.
  rewrite (ReadRoute.bit_value _ _ _ _ R) in F.
  destruct (CsrIrq.taken st),(flag st 89876);try discriminate;reflexivity.
Qed.
Lemma not_retired start env snapshots t y :
  DutTrace.legal start env snapshots (S t) ->
  DutTrace.signal (env t) reset_n_id 1 1 ->
  DutTrace.signal (env (S t)) reset_n_id 1 1 ->
  let st := fst (snapshots t) in
  flag st 89879=false -> 0<=y ->
  RobIndex.phy_pending st (Z.to_nat (RobProgress.address st y)) <> 0 -> used st<=y.
Proof.
  intros L R S st F Y P. destruct (Z_le_gt_dec (used st) y);[assumption|].
  destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
  pose proof (RobSpan.spec d st H) as [_ B].
  set (i:=Z.to_nat y). assert (I:Z.of_nat i=y) by (unfold i;lia).
  assert (V:Priority.event (env t) (env (Datatypes.S t)) st i).
  { split;[exact S|]. split; [exact R|]. apply (proj2 (B i)).
    unfold used in *. lia. }
  pose proof (RobPhysical.event _ _ _ _ _ L V) as Q.
  destruct (proj2 (proj2 (proj2 Q)) i (Nat.le_refl _)) as [_ [_ T]].
  specialize (T (no_interrupt _ _ H F)).
  exfalso. apply P. rewrite <- I,<- RobProgress.index,Nat2Z.id. exact T.
Qed.
Lemma survives start env snapshots t :
  DutTrace.legal start env snapshots (S t) ->
  DutTrace.signal (env t) reset_n_id 1 1 ->
  DutTrace.signal (env (S t)) reset_n_id 1 1 ->
  let st:=fst (snapshots t) in let next:=fst (snapshots (S t)) in
  flag st 89879=false -> current st (redirect next) -> RobRecover.in_window next.
Proof.
  intros L R S st next F [y [Y [E [P G]]]].
  pose proof (DutEdge.previous _ _ _ _ L) as T.
  assert (C:RobCapacity.valid st /\ RobCapacity.bounded st).
  { destruct t as [|t].
    - destruct T as (m & ins & outs & rows & _ & _ & _ & _ & _ & Z & _).
      discriminate (Retire.unique _ _ _ _ _ R Z).
    - exact (RobCapacity.on_trace _ _ _ _ T). }
  destruct (Frame.at_edge _ _ _ _ T) as [d H].
  assert (U:used st<=y).
  { destruct P as [P|P];[|exact P]. apply (not_retired _ _ _ _ _ L R S F (proj1 Y)).
    fold st. now rewrite E. }
  pose proof (proj1 (RobHeadStep.on_trace _ _ _ _ true L R)) as M.
  change (RobCursor.head next=RobHeadStep.update st) in M.
  unfold RobHeadStep.update in M. rewrite F in M.
  assert (A:RobProgress.address next (y-used st)=redirect next).
  { rewrite (RobOrigin.move _ _ _ M). replace (used st+(y-used st)) with y by lia. exact E. }
  unfold RobRecover.in_window,offset.
  replace ((redirect next - RobCursor.head next) mod 128) with (y-used st).
  2: { rewrite <- A. unfold RobProgress.address.
       rewrite Zminus_mod_idemp_l. rewrite Z.add_simpl_l.
       symmetry. apply Z.mod_small. unfold RobCapacity.valid,RobCapacity.bounded in C. lia. }
  pose proof (RobOccupancy.on_trace _ _ _ _ true L R) as N.
  change (Done.count next=RobOccupancy.update st) in N.
  rewrite N,(proj1 (RobCapacity.step d st H (proj1 C))).
  unfold RobCapacity.next_count. rewrite F. destruct (flag st 57664) eqn:Q.
  - rewrite (RobRecover.kept d st H). specialize (G eq_refl). unfold RobCapacity.bounded in C. lia.
  - unfold RobCapacity.bounded in C. lia.
Qed.
Theorem redirects start env snapshots j :
  DutTrace.legal start env snapshots j ->
  branch_contract env snapshots j -> RobHistory.redirects env snapshots j.
Proof.
  intros L B [|t] I S F.
  - destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & Z & _).
    discriminate (Retire.unique _ _ _ _ _ S Z).
  - pose proof (WbRobRetained.prefix _ _ _ _ (Datatypes.S t) L ltac:(lia)) as T.
    destruct (RobRedirect.edge _ _ _ _ T F) as [R [Y X]].
    apply (survives _ _ _ _ T R S Y).
    destruct (B t I R S Y) as [C D].
    destruct X as [[A ->]|[A ->]];auto.
Qed.
Theorem event start env snapshots j i :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots j) in
  Priority.event (env j) (env (S j)) st i ->
  branch_contract env snapshots j ->
  forall k, (k<=i)%nat -> RobHistory.sourced env snapshots j (RobPhysical.index st k).
Proof.
  intros L st V B. exact (RobHistory.event_source _ _ _ _ _ L V
    (redirects _ _ _ _ (DutEdge.previous _ _ _ _ L) B)).
Qed.
End RobSurvival.
