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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutLdEnable HumaDutPriority.
Import LdEnable.
From Huma Require Import HumaDutLdTrace HumaDutCommit HumaDutCsrEvent HumaDutLoadHistory
  HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadAddress HumaDutNpcFetch.
Import LoadLogic.
From Huma Require Import HumaDutReadTree HumaDutReadRoute HumaDutReadZero.
From Huma Require Import HumaDutPc. Import PhysicalPc.
From Huma Require Import HumaDutLdClass HumaDutResultRd.
From Huma Require Import HumaDutRobWrite HumaDutRobMask HumaDutWritePath HumaDutChecker
 HumaDutFetchLine HumaDutRobFlags HumaDutResultPath.
From Huma Require Import HumaDutSlotsBank0 HumaDutCapture0.
From Huma Require Import HumaDutWbBase HumaDutNoWrite HumaDutInterrupt HumaDutReadTrace.
From Huma Require Import HumaDutDestTrace HumaDutRdLookup HumaDutRdPlan HumaDutRdStep HumaDutResultGraph.
From Huma Require Import HumaDutGprAddr HumaDutNoWriteTrace HumaDutArbHistory
  HumaDutArbWriter HumaDutPrfWriter HumaDutPrf HumaDutUValue HumaDutRefBank
  HumaDutWbSelect HumaDutLdStep HumaDutResult HumaDutResultCommon.
From Huma Require Import HumaDutGprData HumaDutGprSplit HumaDutArbReplay HumaDutExLoadReplay.
Module GprCommit.
Local Opaque GprAddr.rd ArbReplay.read UValue.write.
Definition destination prev i :=
  WB.destination (RobMask.writes prev i) (Dest.dest prev i mod 32).
Definition contract (snapshots:nat->IFF) j i :=
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let x := FetchLine.instruction prev i in
  let r := GprAddr.rd st x in
  destination prev i = r /\
  (r <> 0 -> UValue.write st x (prior prev i pc pc_in) = Some (ExLoadReplay.read snapshots j i)).
Lemma controls w d r :
  WB.destination w d = r <->
    WB.writes w d = negb (r =? 0) /\ (r<>0 -> d = r).
Proof.
  rewrite WB.writes_iff. destruct w;cbn [WB.destination].
  - split;[intros ->;auto|]. intros [E D]. destruct (Z.eq_dec r 0) as [->|N];[|exact (D N)].
    destruct (Z.eq_dec d 0) as [->|B];[reflexivity|].
    rewrite (proj2 (Z.eqb_neq _ _) B) in E. discriminate.
  - split;[intros <-;intuition|]. intros [E D]. destruct (Z.eq_dec r 0) as [->|N];[reflexivity|].
    rewrite (proj2 (Z.eqb_neq _ _) N) in E. discriminate.
Qed.
Lemma equivalent start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let i := Slots.slot (env (S j)) in
  PhysicalGuard.active (fst (snapshots (S j))) ->
  (contract snapshots j i <-> GprData.separate snapshots j i).
Proof.
  intros L i A. unfold contract,destination. rewrite controls, <- (ExLoadReplay.on_trace _ _ _ _ i (DutEdge.previous _ _ _ _ L)).
  unfold GprData.separate,GprAddr.needs,GprData.needs.
  cbn [Nat.eqb]. split.
  - intros [[W D] P]. split;[exact W|]. split;[exact D|].
    intros N y V. apply (proj2 (ArbReplay.exact_value _ _ _ _ i _ (DutEdge.previous _ _ _ _ L))).
    specialize (P N). rewrite P in V. now injection V.
  - intros [W [D P]]. split;[exact (conj W D)|].
    intro N. pose proof (GprData.selected_value _ _ _ _ L A N) as V.
    pose proof (proj1 (ArbReplay.exact_value _ _ _ _ i _ (DutEdge.previous _ _ _ _ L)) (P N _ V)) as R.
    rewrite R. exact V.
Qed.
Lemma suppressed prev i :
  destination prev i = 0 <-> RobMask.writes prev i = false.
Proof.
  unfold destination. destruct (RobMask.writes prev i) eqn:W;[|split;reflexivity].
  unfold RobMask.writes in W. apply andb_true_iff in W as [W B].
  apply andb_true_iff in W as [_ N]. apply negb_true_iff,Z.eqb_neq in N.
  apply Z.ltb_lt in B. assert (P:0 <= Dest.dest prev i).
  { unfold Dest.dest. rewrite bitSlice_alt by lia. unfold bitSlice'.
    apply Z.mod_pos_bound;lia. }
  cbn [WB.destination]. rewrite Z.mod_small by lia. split;[contradiction|discriminate].
Qed.
Lemma nonwriter (snapshots:nat->IFF) j i :
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let x := FetchLine.instruction prev i in
  GprSplit.candidate x = false \/ bitSlice x 7 12 = 0 ->
  (contract snapshots j i <-> RobMask.writes prev i = false).
Proof.
  intros prev st x N. unfold contract. cbv zeta. unfold x,prev,st in *. rewrite (GprSplit.zero _ _ N).
  rewrite suppressed. intuition.
Qed.
End GprCommit.
