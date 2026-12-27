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
From Huma Require Import HumaDutSeqBranches HumaDutSeqFault HumaDutReadTree.
From Huma Require Import HumaDutSeqTotal HumaDutUValue.
Import SeqCompare.
From Huma Require Import HumaDutNpcNextMux HumaDutIrqPolicy HumaDutIrqExact
 HumaDutCsrIrq HumaDutLdStep HumaDutRdStep HumaDutRedirect HumaDutDirectTrap
 HumaDutRedirectStep.
From Huma Require Import HumaDutNpcNextImm HumaDutNpcNextField HumaDutNpcNextStep.
Module NpcNextControl.
(* B/J offsets are added to the prior FTQ PC. JALR adds the signed
   immediate to the selected register and clears the low bit. *)
Definition target st x p :=
  if 0x30200073 =? x then word st 74219 else
  if 0x10200073 =? x then word st 73425 else
  if 103 =? LoadHistory.key x then NpcNextMux.even ((SeqCompare.a st + NpcNextImm.immediate x) mod 2^32)
  else (NpcNextImm.immediate x + p) mod 2^32.
Definition successor old st i :=
  let p := prior old i pc pc_in in
  if SeqTotal.taken old st i then target st (FetchLine.instruction old i) p
  else (p + 4) mod 2^32.
Definition paths old st i :=
  if CsrIrq.taken old || CsrIrq.synchronous old then IrqPolicy.paths old st i
  else if negb (word old 89879 =? 0) then Redirect.chosen old = successor old st i
  else if Npc.ctl old i then Npc.target old i = successor old st i
  else SeqTotal.taken old st i = false /\ word old (Npc.rvc i) = 0.
Lemma eligible st x :
  (0x30200073 =? x) = false -> (0x10200073 =? x) = false ->
  SeqTotal.redirect st x = true -> NpcNextImm.enabled x = true.
Proof.
  intros M S. unfold SeqTotal.redirect,NpcNextImm.enabled,NpcNextField.br,NpcNextField.jalr,NpcNextField.jal.
  rewrite M,S. generalize (LoadHistory.key x). intro k.
  destruct (28771 =? k);[reflexivity|]. destruct (24675 =? k);[reflexivity|].
  destruct (20579 =? k);[reflexivity|]. destruct (16483 =? k);[reflexivity|].
  destruct (4195 =? k);[reflexivity|]. destruct (99 =? k);[reflexivity|].
  destruct (103 =? k);[reflexivity|]. exact (fun p => p).
Qed.
Lemma successor_eq start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let old := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  PhysicalGuard.active st -> CsrIrq.arbitration old st ->
  CsrIrq.taken old = false -> CsrIrq.synchronous old = false ->
  NpcNextStep.successor old st i = successor old st i.
Proof.
  intros L st old i A C T S.
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (RdStep.accepted d st old H A C T S) as E.
  pose proof (LoadFetch.fetch _ _ _ _ L A) as Y. fold st i in Y. rewrite E in Y.
  pose proof (FetchLine.previous _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L))) as X.
  fold st old in X. rewrite X in Y.
  unfold NpcNextStep.successor,successor.
  destruct (SeqTotal.taken old st i) eqn:D;[|reflexivity].
  unfold NpcNextStep.target,target.
  destruct (0x30200073 =? FetchLine.instruction old i) eqn:M;[reflexivity|].
  destruct (0x10200073 =? FetchLine.instruction old i) eqn:B;[reflexivity|].
  pose proof (NpcNextImm.bus d st H A E) as V. rewrite Y in V.
  now rewrite (V (eligible _ _ M B D)).
Qed.
Theorem reduce start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let old := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) old i ->
  IrqPolicy.arbitration old st -> paths old st i -> IrqPolicy.paths old st i.
Proof.
  intros L st old i E C P. apply (NpcNextStep.reduce _ _ _ _ L E C).
  change (NpcNextStep.paths old st i). unfold NpcNextStep.paths. unfold paths in P.
  destruct (CsrIrq.taken old) eqn:T;[exact P|].
  destruct (CsrIrq.synchronous old) eqn:S;[exact P|].
  assert (A:CsrIrq.arbitration old st).
  { exact (conj (proj2 (IrqExact.presence_iff _ _ _ _ i L E) (proj1 C)) (proj2 C)). }
  pose proof (successor_eq _ _ _ _ L (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) A T S) as K.
  fold old st i in K. now rewrite K.
Qed.
End NpcNextControl.
