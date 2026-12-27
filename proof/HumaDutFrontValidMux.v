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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqView HumaDutMatchFtqLatch
  HumaDutMatchFtqLogic HumaDutMatchFtqMask HumaDutMatchFtqEdge HumaDutStqPack HumaDutLoadCore.
Import MatchFtq MatchFtqBus MatchFtqMask MatchFtqEdge.
From Huma Require Import HumaDutMatchDiagTrace HumaDutStq.
Import StqPack LoadLogic MatchFtq.
From Huma Require Import HumaDutCsrIrq HumaDutRobDoneGrant HumaDutMatchFront HumaDutMatchF2B HumaDutMatchF2BMask HumaDutMatchF2BRead HumaDutMatchF2BEdge HumaDutMatchHold HumaDutMatchSource.
From Huma Require Import HumaDutFrontCount HumaDutFrontCountEdge HumaDutFrontOccupied HumaDutMatchDecodeBus HumaDutResetPropagate HumaDutResetEval HumaDutResetZero HumaDutExDivTrace HumaDutExDivZero.
From Huma Require Import HumaDutFrontValidPins.
Module FrontValidMux.
Import ExDivZero Unique ResetZero ResetEval FrontValidPins.
Lemma raw_zero d st : observed d st ->
 flag st 158769=false -> FrontCount.size st=0 -> word st 158776=0.
Proof.
 intros H A N.
 pose proof (RobGrant.logical_not _ _ H 158774 64 55 173303 _ ltac:(vm_compute;reflexivity)
   (FrontCount.empty _ _ H)) as F. rewrite N in F.
 pose proof (CsrIrq.land _ _ H 158775 105 628 158773 158774 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 158773 96 131 ltac:(vm_compute;auto)) F) as G.
 pose proof (tap_bit _ _ H 158769 122 240 ltac:(vm_compute;auto)) as B. rewrite A in B.
 pose proof (CsrIrq.lor _ _ H 158776 124 292 158775 158769 _ _ ltac:(vm_compute;reflexivity) G B) as V.
 apply (same d st 158776 1 0). split;[lia|]. destruct (flag st 158773);exact V.
Qed.
Lemma lane d st k p n a u v i : observed d st -> MatchHold.ready st=true ->
 row_at cells p n=Some (assignment k 1 (VExprCond (node 158741) (node a)
    (tap_expr 1 (Tap 260569 8 (Some i) 866 6)))) ->
 located u v a 1 -> 0<=i<8 -> word st a=0 -> word st k=0.
Proof.
 intros H R M P I Z.
 pose proof (tap_bit _ _ H 158741 57 316 ltac:(vm_compute;auto)) as E.
 change (flag st 158741=true) in R. rewrite R in E.
 pose proof (PhysicalPc.get _ _ H a 1 u v P) as D. rewrite Z in D.
 exact (same _ _ _ _ _ (mux _ _ H _ _ _ _ _ _ _ _ _ _ M ltac:(lia) E D
  (good_tap _ _ H 1 (Tap 260569 8 (Some i) 866 6) ltac:(lia)
    ltac:(split;[vm_compute;auto|cbn;repeat split;lia])))).
Qed.
Lemma selecting d st : observed d st -> MatchHold.ready st=true -> valid st data -> valid st stage.
Proof.
 intros H R V. pose proof (ResetPropagate.empty st) as T.
 pose proof (lane d st 173516 131 138 173474 129 827 0 H R ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;auto) ltac:(lia) (V 173474 eq_refl)) as Q0.
 pose proof (ResetPropagate.more _ _ _ T Q0) as T1.
 pose proof (lane d st 173526 342 35 173495 338 10 1 H R ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;auto) ltac:(lia) (V 173495 eq_refl)) as Q1.
 pose proof (ResetPropagate.more _ _ _ T1 Q1) as T2.
 pose proof (lane d st 173537 345 13 173498 342 36 2 H R ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;auto) ltac:(lia) (V 173498 eq_refl)) as Q2.
 pose proof (ResetPropagate.more _ _ _ T2 Q2) as T3.
 pose proof (lane d st 173547 345 14 173502 342 37 3 H R ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;auto) ltac:(lia) (V 173502 eq_refl)) as Q3.
 pose proof (ResetPropagate.more _ _ _ T3 Q3) as T4.
 pose proof (lane d st 173558 345 15 173505 342 38 4 H R ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;auto) ltac:(lia) (V 173505 eq_refl)) as Q4.
 pose proof (ResetPropagate.more _ _ _ T4 Q4) as T5.
 pose proof (lane d st 173568 345 16 173508 342 39 5 H R ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;auto) ltac:(lia) (V 173508 eq_refl)) as Q5.
 pose proof (ResetPropagate.more _ _ _ T5 Q5) as T6.
 pose proof (lane d st 173579 345 17 173511 342 40 6 H R ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;auto) ltac:(lia) (V 173511 eq_refl)) as Q6.
 pose proof (ResetPropagate.more _ _ _ T6 Q6) as T7.
 pose proof (lane d st 173589 345 18 173514 342 41 7 H R ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;auto) ltac:(lia) (V 173514 eq_refl)) as Q7.
 pose proof (ResetPropagate.more _ _ _ T7 Q7) as T8.
 exact T8.
Qed.
End FrontValidMux.
