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
From Huma Require Import HumaDutStq HumaDutCsrIrq.
From Huma Require Import HumaDutNpcNextCond HumaDutNpcNextMux.
From Huma Require Import HumaDutArbBus HumaDutExMulMask HumaDutStqWrite HumaDutNpcNextBru.
From Huma Require Import HumaDutNpcNextPacket HumaDutReadZero HumaDutWbRob HumaDutWbRobLine HumaDutWbRobDecode.
From Huma Require Import HumaDutNpcNextPort HumaDutPrfEdge HumaDutRobDoneIndex.
From Huma Require Import HumaDutNpcNextStage.
Module NpcNextOther.
Import ReadZero.
Record inner := Inner { enable:link; data:link; choice:link; fill:link }.
Record path := Path { pulse:link; payload:link; ctrl:option inner; out:link }.
Definition certified prev s :=
  atwidth (pulse s) 1 /\ atwidth (payload s) 32 /\
  drives (out s) 32 (VExprCond (op (pulse s)) (op (payload s)) (op prev)) /\
  match ctrl s with
  | None => True
  | Some g =>
    atwidth (enable g) 1 /\ atwidth (data g) 32 /\
    drives (choice g) 32 (VExprCond (op (enable g)) (op (data g)) (op prev)) /\
    drives (payload s) 32 (VExprCond (op (pulse s)) (op (choice g)) (op (fill g))) /\
    input_at (id (fill g)) (ReadZero.page (fill g)) (idx (fill g))
  end.
Definition blocked st s :=
  flag st (id (pulse s)) &&
    match ctrl s with Some g => flag st (id (enable g)) | None => true end = false.
Fixpoint valid start xs :=
  match xs with [] => True | s::ss => certified start s /\ valid (out s) ss end.
Fixpoint endpoint start xs :=
  match xs with [] => start | s::ss => endpoint (out s) ss end.
Section Run.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Local Notation G := (Select.good d st 32).
Lemma step prev s v :
  certified prev s -> blocked st s -> G (op prev) v -> G (op (out s)) v.
Proof.
  intros (A & B & M & C) Q P.
  pose proof (tap_bit _ _ H _ _ _ A) as T.
  unfold blocked in Q. destruct (flag st (id (pulse s))) eqn:E.
  - destruct (ctrl s) as [g|];[|discriminate].
    destruct C as (F & D & Y & Z & I).
    pose proof (tap_bit _ _ H _ _ _ F) as W. cbn [andb] in Q. rewrite Q in W.
    pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ false _ _ Y ltac:(lia) W (get d st H _ _ _ _ D) P) as X.
    pose proof (NpcNextStage.default_input _ _ H U _ _ _ _ _ Z I T X) as R.
    exact (LoadLogic.mux _ _ H _ _ _ _ _ _ _ true _ _ M ltac:(lia) T R P).
  - exact (LoadLogic.mux _ _ H _ _ _ _ _ _ _ false _ _ M ltac:(lia) T (get d st H _ _ _ _ B) P).
Qed.
Lemma chain start xs v :
  valid start xs -> Forall (blocked st) xs ->
  G (op start) v -> G (op (endpoint start xs)) v.
Proof.
  revert start. induction xs as [|s ss IH];intros start V Q X;[exact X|].
  inversion Q;subst. exact (IH _ (proj2 V) ltac:(assumption) (step _ _ _ (proj1 V) ltac:(assumption) X)).
Qed.
End Run.
Record row := Row { base:link; nodes:list path; result:link }.
Definition verified n r :=
  id (base r) = RobIndex.phy_idx n - 14 /\ atwidth (base r) 32 /\
  valid (base r) (nodes r) /\ endpoint (base r) (nodes r) = result r /\
  atwidth (result r) 32.
Lemma same d st n r :
  observed d st -> routed d st -> verified n r -> Forall (blocked st) (nodes r) ->
  word st (id (result r)) = word st (RobIndex.phy_idx n - 14).
Proof.
  intros H U (P & B & V & E & G) Q.
  pose proof (chain d st H U _ _ _ V Q (get d st H _ _ _ _ B)) as A.
  rewrite E in A. rewrite <- P. exact (UValue.pin_value _ _ H _ _ _ _ G (proj2 A)).
Qed.
End NpcNextOther.
