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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutSeqFetch HumaDutFetchLine.
From Huma Require Import HumaDutSeqCompare.
Module SeqBranches.
(* Control-flow selection uses the prior FTQ word. Only return privilege
   and target-alignment decisions remain at their circuit nodes. *)
Definition redirect st x :=
  if 0x30200073 =? x then flag st 74196
  else if 0x10200073 =? x then flag st 73407
  else SeqCompare.decision st x.
Lemma arithmetic d st :
  observed d st ->
  SeqDecode.redirect st (word st 209152) = redirect st (word st 209152).
Proof.
  intro H. destruct (get _ _ H 209152 32 197 62 ltac:(vm_compute;auto)) as [D X].
  pose proof (SeqDecode.match32 _ _ H 209472 198 120 0x30200073 (node 209152) _
    ltac:(vm_compute;reflexivity) X ltac:(lia) D) as M.
  pose proof (SeqDecode.match32 _ _ H 209487 198 121 0x10200073 (node 209152) _
    ltac:(vm_compute;reflexivity) X ltac:(lia) D) as S.
  pose proof (SeqDecode.mux _ _ H 73448 830 870 209487 73407 830 390 7200 _ _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) S (SeqCompare.branches d st H)) as X73448.
  pose proof (SeqDecode.mux _ _ H 74258 831 427 209472 74196 831 151 73448 _ _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) M X73448) as X74258.
  exact (eq_trans (eq_sym (ReadRoute.bit_value _ _ _ _ (SeqDecode.decoded d st H)))
    (ReadRoute.bit_value _ _ _ _ X74258)).
Qed.
Definition taken prev st i := redirect st (FetchLine.instruction prev i).
Definition successor prev st i :=
  if taken prev st i then word st 74271 else (prior prev i pc pc_in + 4) mod 2^32.
Definition paths prev st i :=
  if negb (word st 208728 =? 0) then word prev 331438 = word st 224391
  else if negb (word st 99521 =? 0) then word prev 331438 = base (word st 99489)
  else if negb (word prev 89879 =? 0) then word prev 331438 = successor prev st i
  else if ctl prev i then target prev i = successor prev st i
  else taken prev st i = false /\ word prev (rvc i) = 0.
Lemma normal start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  PhysicalGuard.active st -> word st 208728 = 0 -> word st 99521 = 0 ->
  SeqFetch.taken prev st i = taken prev st i.
Proof.
  intros L st prev i A I N. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (LoadFetch.fetch _ _ _ _ L A) as F. fold st i in F.
  unfold LoadDecode.accepted,flag in F. rewrite I,(NpcFetch.normal_fetch d st H A I N) in F.
  change (word st 209152 = LoadFetch.raw st i) in F.
  pose proof (FetchLine.previous _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L))) as J.
  fold prev st in J. unfold SeqFetch.taken,taken. rewrite <- J,<- F. exact (arithmetic d st H).
Qed.
Theorem refine start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  PhysicalGuard.active st -> paths prev st i -> NpcFetch.paths prev st i.
Proof.
  intros L st prev i A P. apply (SeqFetch.refine _ _ _ _ L A).
  change (SeqFetch.paths prev st i). unfold SeqFetch.paths,SeqFetch.successor.
  unfold paths,successor in P.
  destruct (word st 208728 =? 0) eqn:I;[|exact P].
  destruct (word st 99521 =? 0) eqn:N;[|exact P].
  apply Z.eqb_eq in I,N. pose proof (normal _ _ _ _ L A I N) as X.
  fold prev st i in X. now rewrite X.
Qed.
End SeqBranches.
Print Assumptions SeqBranches.refine.
