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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutWbRobMask HumaDutWbRobStep HumaDutWbRobRest HumaDutWbRobKeep
 HumaDutWbRobPending HumaDutRobDoneIndex HumaDutCapture.
Module WbRobCapture.
Import WbRobMask WbRobRest WbRobKeep.
Local Notation net := (row_at cells).
Lemma nested x : bitSlice (bitSlice x 12 19) 4 7 = bitSlice x 16 19.
Proof.
  unfold bitSlice. rewrite Z.shiftr_land,Z.shiftr_shiftr by lia.
  change (Z.land (Z.land (Z.shiftr x 16) 7) 7 = Z.land (Z.shiftr x 16) 7).
  rewrite <- Z.land_assoc,Z.land_diag. reflexivity.
Qed.
Definition reuse st t := flag st (id (alloc t)).
Definition allocated st t := bitSlice (word st (id (fresh t))) 16 19.
Definition remaining st t := pending st (Next (last7 t)).
Lemma outcome start env snapshots j n t :
  DutTrace.legal start env snapshots (S j) -> verified net n t ->
  let st := fst (snapshots j) in let after := fst (snapshots (S j)) in
  RobIndex.phy_pending after n =
  if flag st PhysicalGuard.running then
    if reuse st t then allocated st t else remaining st t
  else 0.
Proof.
  intros L (_ & _ & _ & B & W & Slice & A & F & M & R & N & C) st after.
  destruct (DutEdge.at_edge _ _ _ _ L) as [e [G U]].
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [X Y]]].
  destruct (Y _ _ _ Retire.reset_row) as [z [Z V]]. destruct (bool1 z Z) as [b ->].
  assert (I : rd d st 2 = value 1 (Z.b2z b)) by exact (eq_trans (X _ _ _ Retire.reset_row) V).
  assert (Enabled : flag st PhysicalGuard.running = b).
  { destruct (Retire.reset_path _ _ b H I) as [_ Q]. fold st in Q.
    unfold flag,word. rewrite Q. destruct b;reflexivity. }
  assert (FF : Capture.ff 3 (tapped (dest t) 3) (WbRobRest.slice t)).
  { split;[reflexivity|]. split;[lia|]. split; [|exact C].
    split; [exact (width_of _ _ _ R)|cbn;lia]. }
  pose proof (Capture.capture e st after G U _ _ _ FF) as Cap.
  change (word after (id (dest t)) = bitSlice (word st (id (gated t))) 16 19) in Cap.
  pose proof (available _ B) as VB.
  pose proof (ArbBus.evaluate d st _ H VB) as GB. rewrite W in GB.
  pose proof (ArbBus.slice d st _ 12 7 _ H VB ltac:(lia) ltac:(lia)
    ltac:(rewrite W;lia) Slice) as Extract.
  change (bitSlice (ArbBus.val st (packed t)) 12 19 = word st (id (last7 t))) in Extract.
  pose proof (LoadLogic.mux d st H _ _ _ 146 _ _ _ _ _ _ M ltac:(lia)
    (tap_bit d st H _ _ _ A) (PhysicalPc.get d st H _ _ _ _ F) GB) as J.
  pose proof (masked_value d st H _ 146 _ b _ R ltac:(lia) (proj1 J) I (proj2 J)) as Q.
  rewrite (proj1 (typed d st H _ _ _ _ (width_of _ _ _ R))) in Q.
  unfold RobIndex.phy_pending. rewrite <- N, Cap, Enabled.
  unfold word at 1. rewrite Q. destruct b;[|reflexivity].
  unfold reuse. destruct (flag st (id (alloc t))); [reflexivity|].
  change (bitSlice (ArbBus.val st (packed t)) 16 19 = bitSlice (word st (id (last7 t))) 4 7).
  rewrite <- Extract. symmetry. apply nested.
Qed.
Lemma preserved d st n t :
  observed d st -> verified net n t ->
  Z.testbit (WbRobPending.residual st n) 0 = false ->
  Z.testbit (remaining st t) 0 = false.
Proof.
  intros H (E & T & L & _) Done. unfold WbRobPending.residual in Done.
  rewrite E in Done. exact (all_ports d st H _ _ _ L T Done).
Qed.
End WbRobCapture.
