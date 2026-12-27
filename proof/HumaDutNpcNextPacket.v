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
Module NpcNextPacket.
Import ArbBus.
Definition valid_bit (l:bool) := if l then 53166 else 53144.
Definition issued st l := flag st (valid_bit l).
Definition packet (l:bool) := if l then 53287 else 53283.
Definition tag st l := word st (NpcNextBru.lane l 236636).
Definition section st l i n := StqWrite.cut (word st (packet l)) i n.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma masked k p n b g :
  width b = 193 -> valid b ->
  row_at cells p n = Some (assignment k 193 (VExprBinOp VBinBAnd (expr b) (ExMulMask.mask193 (node g)))) ->
  PhysicalGuard.read d st g true -> word st k = val st b.
Proof.
  intros W V L M. pose proof (ExMulMask.expand193 d st (node g) true M) as Y.
  pose proof (evaluate _ _ _ H V) as U. rewrite W in U. destruct U as [B X].
  assert (P:located p n k 193) by (unfold located; rewrite L;split;reflexivity).
  assert (R:rd d st k = value 193 (val st b)).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ L). apply Pack.resize_same;[lia|exact B|].
    unfold ev. cbn [evalExpr]. fold (ev d st). rewrite X,Y.
    change (Sret (HMapBits (szBAnd (Build_SZ (val st b) 193 false)
      (Build_SZ (2^193-1) 193 false))) = value 193 (val st b)).
    rewrite (Pack.mask 193 _ ltac:(lia) B). reflexivity. }
  rewrite (proj1 (typed _ _ H _ _ _ _ P)) in R. unfold word. rewrite R. reflexivity.
Qed.
Definition data0 := (Cat (Cat (Wire 1 (Tap 53144 1 None 296 113))
    (Cat (Cat (Zero 39)
    (Wire 7 (Tap 236619 7 None 849 647)))
    (Cat (Wire 1 (Tap 236618 1 None 849 646))
    (Wire 32 (Tap 53145 32 None 23 742)))))
    (Cat (Cat (Cat (Cat (Wire 5 (Tap 236633 5 None 849 661))
    (Wire 7 (Tap 236636 7 None 849 664)))
    (Cat (Wire 1 (Tap 236635 1 None 849 663))
    (Wire 32 (Tap 56546 32 None 114 768))))
    (Cat (Cat (Wire 1 (Tap 56551 1 None 118 376))
    (Wire 1 (Tap 56545 1 None 108 80)))
    (Cat (Wire 5 (Tap 236616 5 None 849 644))
    (Wire 6 (Tap 236623 6 None 849 651)))))
    (Cat (Cat (Cat (Wire 32 (Tap 236634 32 None 849 662))
    (Wire 1 (Tap 236624 1 None 849 652)))
    (Cat (Wire 3 (Tap 236627 3 None 849 655))
    (Wire 5 (Tap 236628 7 (Some 2) 849 656))))
    (Cat (Cat (Wire 1 (Tap 236630 1 None 849 658))
    (Wire 6 (Tap 236643 6 None 849 671)))
    (Cat (Wire 1 (Tap 236642 1 None 849 670))
    (Wire 6 (Tap 236632 6 None 849 660))))))).
Lemma valid0 : valid data0.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma extract0 : issued st false = true ->
  section st false 68 32 = NpcNextBru.diag st false /\
  section st false 101 7 = tag st false /\
  section st false 108 5 = NpcNextBru.op st false.
Proof.
  intro I. change (flag st 53144 = true) in I.
  pose proof (tap_bit _ _ H 53144 296 113 ltac:(vm_compute;auto)) as A. rewrite I in A.
  assert (B:PhysicalGuard.read d st 53280 false).
  { apply (Frame.compute d st H 53280 1 297 809 (VExprUniOp VUniNeg (RV.resize 1 (node 53144))) 0 ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in A. rewrite A. reflexivity. }
  assert (C:PhysicalGuard.read d st 53281 true).
  { apply (Frame.compute d st H 53281 1 302 488 (VExprBinOp VBinAdd (node 53280) (RV.lit 1 1)) 1 ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in B. rewrite B. reflexivity. }
  pose proof (gate_and _ _ H 53282 306 205 53144 53281 _ _ ltac:(vm_compute;reflexivity) A C) as D.
  pose proof (masked 53283 309 0 data0 53282 eq_refl valid0 ltac:(vm_compute;reflexivity) D) as E.
  unfold section. change (word st 53283) with (word st (packet false)) in E. rewrite E. split; [|split].
  - exact (slice _ _ data0 68 32 (Some (Tap 56546 32 None 114 768)) H valid0 ltac:(lia) ltac:(lia) ltac:(change (68+32<=193);lia) eq_refl).
  - exact (slice _ _ data0 101 7 (Some (Tap 236636 7 None 849 664)) H valid0 ltac:(lia) ltac:(lia) ltac:(change (101+7<=193);lia) eq_refl).
  - exact (slice _ _ data0 108 5 (Some (Tap 236633 5 None 849 661)) H valid0 ltac:(lia) ltac:(lia) ltac:(change (108+5<=193);lia) eq_refl).
Qed.
Definition data1 := (Cat (Cat (Wire 1 (Tap 53166 1 None 296 114))
    (Cat (Cat (Zero 39)
    (Wire 7 (Tap 236648 7 None 849 676)))
    (Cat (Wire 1 (Tap 236647 1 None 849 675))
    (Wire 32 (Tap 53167 32 None 23 743)))))
    (Cat (Cat (Cat (Cat (Wire 5 (Tap 236662 5 None 849 690))
    (Wire 7 (Tap 236665 7 None 849 693)))
    (Cat (Wire 1 (Tap 236664 1 None 849 692))
    (Wire 32 (Tap 56570 32 None 114 770))))
    (Cat (Cat (Wire 1 (Tap 56574 1 None 118 377))
    (Wire 1 (Tap 56569 1 None 108 82)))
    (Cat (Wire 5 (Tap 236645 5 None 849 673))
    (Wire 6 (Tap 236652 6 None 849 680)))))
    (Cat (Cat (Cat (Wire 32 (Tap 236663 32 None 849 691))
    (Wire 1 (Tap 236653 1 None 849 681)))
    (Cat (Wire 3 (Tap 236656 3 None 849 684))
    (Wire 5 (Tap 236657 7 (Some 2) 849 685))))
    (Cat (Cat (Wire 1 (Tap 236659 1 None 849 687))
    (Wire 6 (Tap 236672 6 None 849 700)))
    (Cat (Wire 1 (Tap 236671 1 None 849 699))
    (Wire 6 (Tap 236661 6 None 849 689))))))).
Lemma valid1 : valid data1.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma extract1 : issued st true = true ->
  section st true 68 32 = NpcNextBru.diag st true /\
  section st true 101 7 = tag st true /\
  section st true 108 5 = NpcNextBru.op st true.
Proof.
  intro I. change (flag st 53166 = true) in I.
  pose proof (tap_bit _ _ H 53166 296 114 ltac:(vm_compute;auto)) as A. rewrite I in A.
  assert (B:PhysicalGuard.read d st 53284 false).
  { apply (Frame.compute d st H 53284 1 297 815 (VExprUniOp VUniNeg (RV.resize 1 (node 53166))) 0 ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in A. rewrite A. reflexivity. }
  assert (C:PhysicalGuard.read d st 53285 true).
  { apply (Frame.compute d st H 53285 1 302 499 (VExprBinOp VBinAdd (node 53284) (RV.lit 1 1)) 1 ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in B. rewrite B. reflexivity. }
  pose proof (gate_and _ _ H 53286 306 215 53166 53285 _ _ ltac:(vm_compute;reflexivity) A C) as D.
  pose proof (masked 53287 309 3 data1 53286 eq_refl valid1 ltac:(vm_compute;reflexivity) D) as E.
  unfold section. change (word st 53287) with (word st (packet true)) in E. rewrite E. split; [|split].
  - exact (slice _ _ data1 68 32 (Some (Tap 56570 32 None 114 770)) H valid1 ltac:(lia) ltac:(lia) ltac:(change (68+32<=193);lia) eq_refl).
  - exact (slice _ _ data1 101 7 (Some (Tap 236665 7 None 849 693)) H valid1 ltac:(lia) ltac:(lia) ltac:(change (101+7<=193);lia) eq_refl).
  - exact (slice _ _ data1 108 5 (Some (Tap 236662 5 None 849 690)) H valid1 ltac:(lia) ltac:(lia) ltac:(change (108+5<=193);lia) eq_refl).
Qed.
Lemma extract l : issued st l = true ->
  section st l 68 32 = NpcNextBru.diag st l /\
  section st l 101 7 = tag st l /\
  section st l 108 5 = NpcNextBru.op st l.
Proof. destruct l; [exact extract1|exact extract0]. Qed.
End Run.
End NpcNextPacket.
