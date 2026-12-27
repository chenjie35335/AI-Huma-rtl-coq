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
Module NpcNextCapture.
Import ReadZero NpcNextStage.
Definition whole p := Tap (id p) 32 None (ReadZero.page p) (idx p).
Record entry := Entry {
  branches : path; bundle : ArbBus.bus;
  alloc : link; fresh: link; next: link; latch: link; ff: link }.
Definition field r := t (latch r) 146 114.
Definition source r := out (last (branches r)).
Definition physical n := RobIndex.phy_idx n - 14.
Definition diag st n := word st (physical n).
Definition valid n r :=
  NpcNextStage.valid (Z.of_nat n) (branches r) /\
  ArbBus.width (bundle r) = 146 /\ ArbBus.valid (bundle r) /\
  ArbBus.field (bundle r) 114 32 = Some (Some (whole (source r))) /\
  atwidth (alloc r) 1 /\ atwidth (fresh r) 146 /\
  drives (next r) 146 (VExprCond (op (alloc r)) (op (fresh r)) (ArbBus.expr (bundle r))) /\
  drives (latch r) 146 (keep 146 (op (next r))) /\
  id (ff r) = physical n /\
  row_at cells (ReadZero.page (ff r)) (idx (ff r)) =
    Some (RV.Eqn (id (ff r)) 32 true None (RV.resize 32 (tap_expr 32 (field r)))).
Definition preserved st r := flag st (id (alloc r)) = false.
Lemma clock st after n r :
  PrfEdge.timing st after -> valid n r -> preserved st r ->
  diag after n = word st (id (source r)).
Proof.
  intros (d & a & H & U & R & J & Y) (_ & W & V & F & A & D & N & L & P & T) Q.
  pose proof (ArbBus.evaluate _ _ _ H V) as E. rewrite W in E.
  pose proof (tap_bit _ _ H _ _ _ A) as C. unfold preserved in Q. rewrite Q in C.
  pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ false _ _ N ltac:(lia) C
    (get d st H _ _ _ _ D) E) as B.
  change (Select.good d st 146 (op (next r)) (ArbBus.val st (bundle r))) in B.
  pose proof (masked_value d st H _ 146 _ true _ L ltac:(lia) (proj1 B) R (proj2 B)) as K.
  pose proof (width_of _ _ _ L) as Z0.
  assert (X:word st (id (latch r)) = ArbBus.val st (bundle r)).
  { rewrite (proj1 (typed _ _ H _ _ _ _ Z0)) in K. unfold word. rewrite K. reflexivity. }
  destruct (good_tap a st J 32 (field r) ltac:(lia)
    ltac:(split;[exact Z0|unfold field,t;cbn;lia])) as [I S].
  pose proof (Pack.resize_same a st 32 _ _ ltac:(lia) I S) as U0.
  pose proof (Y _ _ _ T eq_refl eq_refl _ U0) as O.
  cbn [RV.lhs] in O. unfold diag. rewrite <- P.
  unfold word at 1. rewrite O.
  change (StqWrite.cut (word st (id (latch r))) 114 32 = word st (id (source r))).
  rewrite X. exact (ArbBus.slice _ _ _ 114 32 _ H V ltac:(lia) ltac:(lia) ltac:(lia) F).
Qed.
Lemma write st after n r l :
  PrfEdge.timing st after -> valid n r -> preserved st r -> (n<128)%nat ->
  selected st (Z.of_nat n) l -> diag after n = NpcNextBru.diag st l.
Proof.
  intros M V P N S. rewrite (clock _ _ _ _ M V P). destruct M as (d & a & H & U & _).
  pose proof (apply_path _ _ _ _ _ H U (proj1 V) ltac:(lia) S) as T.
  destruct (proj1 V) as [_ [_ [_ [_ [_ [_ G]]]]]].
  exact (UValue.pin_value _ _ H _ _ _ _ (width_of _ _ _ G) (proj2 T)).
Qed.
End NpcNextCapture.
