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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
Import StqUpdate StqWrite StqTrace.
From Huma Require Import HumaDutStqStaResult HumaDutStqStaHistory HumaDutStqStaWitness
  HumaDutLoadAddress HumaDutLoadDecode HumaDutEdgeRetire HumaDutWalkNextGate
  HumaDutWalkNextBare HumaDutWalkNextBareTrace HumaDutReadRoute.
Module StqStaMode.
Import LoadLogic.
Definition effective st status priv :=
  if grab st status 17 1 =? 1 then grab st status 11 2 else word st (id priv).
Definition data_mode status priv :=
  VExprCond (slice status 32 17 1) (slice status 32 11 2) (ref priv).
Definition mstatus := Pin 235490 848 849.
Definition privilege := Pin 235493 848 852.
Definition prev_status := Pin 232778 846 812.
Definition prev_priv := Pin 232776 846 810.
Definition reference := Pin 212758 11 68.
Definition direct st :=
  (effective st mstatus privilege =? 3) || negb (grab st StqStaResult.satp 31 1 =? 1).
Definition route out status priv :=
  at_pin status 32 /\ at_pin priv 2 /\ drives out 2 (data_mode status priv).
Lemma checked :
  route StqStaResult.mode mstatus privilege /\ route reference prev_status prev_priv.
Proof. vm_compute. repeat constructor. Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma mode_value out status priv :
  route out status priv -> word st (id out) = effective st status priv.
Proof.
  intros [P [Q T]].
  destruct (fragment _ _ H status 32 17 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) P) as [A X].
  destruct (fragment _ _ H status 32 11 2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) P) as [B Y].
  destruct (full _ _ H priv 2 ltac:(lia) Q) as [C Z].
  apply (result _ _ H _ _ _ _ T). apply (compute _ _ H _ _ _ _ _ _ T).
  unfold data_mode,effective. change (0<=grab st status 17 1<2) in A.
  apply resize_same;[lia|destruct (_ =? _);assumption|].
  unfold ev. cbn [evalExpr]. unfold ev in X,Y,Z. rewrite X,Y,Z.
  assert (grab st status 17 1=0 \/ grab st status 17 1=1) as [->| ->] by lia;reflexivity.
Qed.
Lemma effective_dut : StqStaResult.direct st = direct st.
Proof.
  unfold StqStaResult.direct,direct. now rewrite (mode_value _ _ _ (proj1 checked)).
Qed.
Lemma enabled :
  flag st 99402 =
    (flag st 212721 && negb (effective st prev_status prev_priv =? 3)) && WalkGate.mode st.
Proof.
  assert (B:PhysicalGuard.read d st 99393 (negb (word st 212758 =? 3))).
  { apply (compute _ _ H 99393 1 42 282 (VExprBinOp VBinLt (node 212758) (RV.lit 2 3)) _
      ltac:(vm_compute;reflexivity)).
    destruct (full _ _ H reference 2 ltac:(lia) ltac:(vm_compute;auto)) as [N V].
    change (0<=word st 212758<4) in N. change (ev d st (node 212758)=value 2 (word st 212758)) in V.
    unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in V. rewrite V.
    assert (word st 212758=0 \/ word st 212758=1 \/ word st 212758=2 \/ word st 212758=3)
      as [-> | [-> | [-> | ->]]] by lia;reflexivity. }
  pose proof (gate_and _ _ H 99397 828 352 212721 99393 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 212721 828 249 ltac:(vm_compute;auto)) B) as X.
  rewrite (ReadRoute.bit_value _ _ _ _ (proj2 (WalkGate.satp_bits _ _ H))).
  unfold WalkGate.enabled_d. rewrite (ReadRoute.bit_value _ _ _ _ X).
  rewrite <- (mode_value _ _ _ (proj2 checked)). reflexivity.
Qed.
End Run.
Theorem synced start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old:=fst (snapshots j) in let st:=fst (snapshots (S j)) in
  flag st 99402 = flag st 212721 && negb (direct old).
Proof.
  intros L old st. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  destruct (Frame.at_edge _ _ _ _ L) as [f F].
  pose proof (EdgeRetire.capture d old st 232778 32 235490 846 812 848 849
    H U ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)) as A.
  pose proof (EdgeRetire.capture d old st 232776 2 235493 846 810 848 852
    H U ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)) as B.
  assert (K:effective st prev_status prev_priv = effective old mstatus privilege).
  { unfold effective,grab,word. cbn [prev_status prev_priv mstatus privilege id]. now rewrite A,B. }
  pose proof (WalkOrigin.captured_mode _ _ _ _ L) as M.
  change (WalkGate.mode st = (grab old StqStaResult.satp 31 1 =? 1)) in M.
  unfold direct. rewrite (enabled f st F),K,M,negb_orb,negb_involutive,andb_assoc. reflexivity.
Qed.
End StqStaMode.
