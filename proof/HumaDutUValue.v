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
From Huma Require Import HumaDutNoWrite HumaDutResult HumaDutResultCommon HumaDutResultGraph
  HumaDutLdStep HumaDutWbBase HumaDutPrf.
Import NoWrite.
From Huma Require Import HumaDutRdDecode HumaDutRdPlan HumaDutRdLookup HumaDutRdStep.
From Huma Require Import HumaDutUpper HumaDutUData HumaDutUJump.
Import Upper.
Module UValue.
Definition result x p := if x mod 128 =? 23 then (uimm x + p) mod 2^32 else uimm x.
Definition write st x p :=
  if (x mod 128 =? 23) || (x mod 128 =? 55) then Some (result x p)
  else if (x mod 128 =? 103) || (x mod 128 =? 111) then
    if (103 =? UJump.code x) || (111 =? x mod 128) then Some ((p+4) mod 2^32) else None
  else option_map (ResultPath.payload st) (RdLookup.source st x).
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma add x p :
  good d st 32 (node 21386) x -> holds d st 104617 32 p ->
  holds d st 227995 32 ((x+p) mod 2^32).
Proof.
  intros [X T] [P R]. split;[apply Z.mod_pos_bound;lia|].
  apply (compute _ _ H 227995 32 468 5 (VExprBinOp VBinAdd (node 21386) (node 104617)) _
    ltac:(vm_compute;reflexivity)).
  unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold ev,node in T. cbn [evalExpr] in T.
  unfold rd in R. rewrite T,R.
  change (value 32 (Z.land (((x mod 2^32+p mod 2^32) mod 2^32) mod 2^32) (Z.ones 32)) =
    value 32 ((x+p) mod 2^32)).
  rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ P) by lia. reflexivity.
Qed.
Lemma pin_value k p n z :
  located p n k 32 -> rd d st k = value 32 z -> word st k = z.
Proof.
  intros L R. rewrite (proj1 (typed _ _ H _ _ _ _ L)) in R. unfold word. rewrite R. reflexivity.
Qed.
Lemma value_on_bus p :
  holds d st 104617 32 p -> PhysicalGuard.active st -> LoadDecode.accepted st = true ->
  word st 208728 = 0 -> word st 99521 = 0 ->
  let x := word st 209152 in
  option_map (ResultPath.payload st) (RdLookup.source st x) = write st x p.
Proof.
  intros P A E I N x. unfold write.
  destruct ((x mod 128 =? 23) || (x mod 128 =? 55)) eqn:U.
  - apply orb_true_iff in U. rewrite !Z.eqb_eq in U. change (upper x) in U.
    rewrite (Upper.select _ _ U). pose proof (UData.immediate _ _ H A E U) as D.
    unfold result. destruct (x mod 128 =? 23).
    + exact (f_equal (@Some Z) (pin_value 227995 468 5 _ ltac:(vm_compute;auto) (proj2 (add _ _ D P)))).
    + exact (f_equal (@Some Z) (pin_value 21386 465 217 _ ltac:(vm_compute;auto) (proj2 D))).
  - destruct ((x mod 128 =? 103) || (x mod 128 =? 111)) eqn:J;[|reflexivity].
    apply orb_true_iff in J. rewrite !Z.eqb_eq in J. change (UJump.jump x) in J.
    unfold x. rewrite (UJump.accepted _ _ H A I N J).
    destruct ((103 =? UJump.code (word st 209152)) || (111 =? word st 209152 mod 128));[|reflexivity].
    exact (f_equal (@Some Z) (pin_value 230705 109 846 _ ltac:(vm_compute;auto) (proj2 (add4 _ _ H _ P)))).
Qed.
End Circuit.
End UValue.
