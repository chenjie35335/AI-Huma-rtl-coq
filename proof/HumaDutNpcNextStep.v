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
Module NpcNextStep.
Definition target st x p :=
  if 0x30200073 =? x then word st 74219 else
  if 0x10200073 =? x then word st 73425 else
  if 103 =? LoadHistory.key x then NpcNextMux.even ((SeqCompare.a st + word st 21386) mod 2^32)
  else (word st 21386 + p) mod 2^32.
Definition successor old st i :=
  let p := prior old i pc pc_in in
  if SeqTotal.taken old st i then target st (FetchLine.instruction old i) p
  else (p + 4) mod 2^32.
Definition paths old st i :=
  if CsrIrq.taken old || CsrIrq.synchronous old then IrqPolicy.paths old st i
  else if negb (word old 89879 =? 0) then Redirect.chosen old = successor old st i
  else if Npc.ctl old i then Npc.target old i = successor old st i
  else SeqTotal.taken old st i = false /\ word old (Npc.rvc i) = 0.
Lemma add_reg d st (H:observed d st) :
  word st 212477 = (SeqCompare.a st + word st 21386) mod 2^32.
Proof.
  destruct (get _ _ H 215200 32 826 228 ltac:(vm_compute;auto)) as [P R].
  destruct (get _ _ H 21386 32 465 217 ltac:(vm_compute;auto)) as [X T].
  apply (UValue.pin_value _ _ H 212477 826 343 _ ltac:(vm_compute;auto)).
  apply (compute _ _ H 212477 32 826 343 (VExprBinOp VBinAdd (node 215200) (node 21386)) _
    ltac:(vm_compute;reflexivity)).
  unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in R,T. rewrite R,T.
  change (value 32 (Z.land (((word st 215200 mod 2^32 + word st 21386 mod 2^32) mod 2^32) mod 2^32)
    (Z.ones 32)) = value 32 ((word st 215200 + word st 21386) mod 2^32)).
  rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ P) by lia. reflexivity.
Qed.
Lemma target_eq d st p (H:observed d st) :
  holds d st 104617 32 p -> forall x, NpcNextMux.target st x = target st x p.
Proof.
  intros P x. unfold NpcNextMux.target,NpcNextMux.jump,target.
  pose proof (UValue.add _ _ H _ _ (get _ _ H 21386 32 465 217 ltac:(vm_compute;auto)) P) as Y.
  rewrite (add_reg _ _ H), (UValue.pin_value _ _ H 227995 468 5 _ ltac:(vm_compute;auto) (proj2 Y)).
  reflexivity.
Qed.
Lemma normal start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let old := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  PhysicalGuard.active st -> CsrIrq.arbitration old st ->
  CsrIrq.taken old = false -> CsrIrq.synchronous old = false ->
  SeqTotal.successor old st i = successor old st i.
Proof.
  intros L st old i A C T S.
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (RdStep.accepted d st old H A C T S) as E.
  pose proof (LoadFetch.fetch _ _ _ _ L A) as Y. fold st i in Y. rewrite E in Y.
  destruct (Slots.on_trace _ _ _ _ L) as [B G].
  pose proof (FetchLine.previous _ _ _ _ i L B) as X.
  fold st old in X. rewrite X in Y.
  pose proof (G _ pc_checked) as P. unfold Bus.selected in P.
  rewrite (Capture.previous _ _ _ _ _ _ _ L pc_ff) in P.
  change (DutTrace.signal st 104617 32 (prior old i pc pc_in)) in P.
  assert (Q : holds d st 104617 32 (prior old i pc pc_in)).
  { exact (conj (proj1 P) (read_at _ _ H 104617 32 105 115 _ ltac:(vm_compute;auto) P)). }
  pose proof (LdStep.irq d st H A) as I. rewrite <- (proj1 C),T in I.
  rewrite (proj2 C T) in S.
  pose proof (NpcNextMux.chosen d st H A
    (LdStep.zero d st H 208728 160 14 ltac:(vm_compute;auto) I)
    (LdStep.zero d st H 99521 831 429 ltac:(vm_compute;auto) S)) as F.
  rewrite Y,(target_eq _ _ _ H Q) in F.
  unfold SeqTotal.successor,successor.
  destruct (SeqTotal.taken old st i) eqn:D;[exact (F D)|reflexivity].
Qed.
Theorem reduce start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let old := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) old i ->
  IrqPolicy.arbitration old st -> paths old st i -> IrqPolicy.paths old st i.
Proof.
  intros L st old i E C P. unfold paths in P.
  destruct (CsrIrq.taken old) eqn:T;[exact P|].
  destruct (CsrIrq.synchronous old) eqn:S;[exact P|].
  assert (A:CsrIrq.arbitration old st).
  { exact (conj (proj2 (IrqExact.presence_iff _ _ _ _ i L E) (proj1 C)) (proj2 C)). }
  pose proof (normal _ _ _ _ L (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) A T S) as K.
  fold old st i in K. unfold IrqPolicy.paths,DirectTrap.paths,RedirectStep.paths.
  rewrite T,S,K. exact P.
Qed.
End NpcNextStep.
