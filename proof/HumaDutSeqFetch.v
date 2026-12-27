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
From Huma Require Import HumaDutSeqDecode HumaDutFetchLine.
Module SeqFetch.
(* Exclude only the branch and jump major opcodes and the two exact
   privilege-return instructions. CSR operations share the SYSTEM major
   opcode but do not redirect by themselves. *)
Definition ordinary x :=
  x <> 0x30200073 /\ x <> 0x10200073 /\
  LoadHistory.opcode x <> 99 /\ LoadHistory.opcode x <> 103 /\ LoadHistory.opcode x <> 111.
Lemma key_low x : LoadHistory.key x mod 128 = LoadHistory.opcode x.
Proof.
  unfold LoadHistory.key, LoadHistory.opcode, LoadHistory.funct3.
  pose proof (bitSlice_bounds 12 15 x) as A. pose proof (bitSlice_bounds 0 7 x) as B.
  change (0 <= bitSlice x 12 15 < 2^3) in A. change (0 <= bitSlice x 0 7 < 2^7) in B.
  pose proof (LdClass.low (bitSlice x 12 15) (bitSlice x 0 7) 3 12 ltac:(lia)) as T.
  unfold parts in T. rewrite (Z.mod_small _ _ A), (Z.mod_small (bitSlice x 0 7) (2^12) ltac:(lia)),
    (Z.mod_small _ 128 B) in T. exact T.
Qed.
Lemma fallthrough st x : ordinary x -> SeqDecode.redirect st x = false.
Proof.
  intros (M & S & B & J & D).
  assert (K : forall c, c mod 128 = 99 \/ c mod 128 = 103 -> (c =? LoadHistory.key x) = false).
  { intros c H. apply Z.eqb_neq. intros ->. rewrite key_low in H. destruct H;congruence. }
  unfold SeqDecode.redirect.
  rewrite (proj2 (Z.eqb_neq 0x30200073 x) ltac:(congruence)),
      (proj2 (Z.eqb_neq 0x10200073 x) ltac:(congruence)),
      (proj2 (Z.eqb_neq 111 (LoadHistory.opcode x)) ltac:(congruence)).
  repeat rewrite K by (first [left;reflexivity |right;reflexivity]). reflexivity.
Qed.
Definition taken prev st i := SeqDecode.redirect st (FetchLine.instruction prev i).
Definition successor prev st i :=
  if taken prev st i then word st 74271 else (prior prev i pc pc_in + 4) mod 2^32.
Definition paths prev st i :=
  if negb (word st 208728 =? 0) then word prev 331438 = word st 224391
  else if negb (word st 99521 =? 0) then word prev 331438 = base (word st 99489)
  else if negb (word prev 89879 =? 0) then word prev 331438 = successor prev st i
  else if ctl prev i then target prev i = successor prev st i
  else taken prev st i = false /\ word prev (rvc i) = 0.
Lemma decoded start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  PhysicalGuard.active st -> word st 208728 = 0 -> word st 99521 = 0 ->
  word st 98991 = Z.b2z (taken prev st i).
Proof.
  intros L st prev i A I N. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (LoadFetch.fetch _ _ _ _ L A) as F. fold st i in F.
  unfold LoadDecode.accepted,flag in F. rewrite I,(NpcFetch.normal_fetch d st H A I N) in F.
  change (word st 209152 = LoadFetch.raw st i) in F.
  rewrite (SeqDecode.branch_gate d st H A I N), F.
  unfold taken,st,prev. now rewrite (FetchLine.previous _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L))).
Qed.
Theorem refine start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  PhysicalGuard.active st -> paths prev st i -> NpcFetch.paths prev st i.
Proof.
  intros L st prev i A P. unfold paths,successor in P. unfold NpcFetch.paths.
  destruct (word st 208728 =? 0) eqn:I; [|exact P].
  destruct (word st 99521 =? 0) eqn:N; [|exact P].
  apply Z.eqb_eq in I,N.
  pose proof (decoded _ _ _ _ L A I N) as X. fold prev st i in X. rewrite X.
  destruct (negb (word prev 89879 =? 0)), (ctl prev i), (taken prev st i);
    try exact P; destruct P as [P R]; [discriminate P|exact (conj eq_refl R)].
Qed.
Theorem sequential start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  PhysicalGuard.active st -> word st 208728 = 0 -> word st 99521 = 0 ->
  word prev 89879 = 0 -> ctl prev i = false ->
  ordinary (FetchLine.instruction prev i) -> word prev (rvc i) = 0 ->
  NpcFetch.paths prev st i.
Proof.
  intros L st prev i A I N F C O R. apply (refine _ _ _ _ L A).
  change (paths prev st i). unfold paths,taken. rewrite I,N,F,C.
  exact (conj (fallthrough st _ O) R).
Qed.
End SeqFetch.
Print Assumptions SeqFetch.refine.
