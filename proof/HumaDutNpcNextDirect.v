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
From Huma Require Import HumaDutUpper HumaDutUChain.
Import Upper.
From Huma Require Import HumaDutUData HumaDutSeqDecode HumaDutStatusBits.
From Huma Require Import HumaDutNpcNextField.
Import NpcNextField.
From Huma Require Import HumaDutNpcNextSlices HumaDutUMux.
Import NpcNextSlices.
Module NpcNextDirect.
Definition ext n s := if s =? 0 then 0 else 2^n-1.
Definition offset_b x :=
  let s := field x 31 1 in
  parts (parts (ext 19 s) s 19 1)
    (parts (parts (field x 7 1) (field x 25 6) 1 6)
           (parts (field x 8 4) 0 4 1) 7 5) 20 12.
Definition offset_j x :=
  let s := field x 31 1 in
  parts (parts (ext 11 s) s 11 1)
    (parts (parts (field x 12 8) (field x 20 1) 8 1)
           (parts (field x 21 10) 0 10 1) 9 11) 12 20.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st).
Let x := word st 209152.
Hypothesis A:PhysicalGuard.active st.
Hypothesis E:LoadDecode.accepted st = true.
Lemma fill k p n t w s :
  row_at cells p n = Some (assignment k w (VExprCond (node t) (RV.lit w (2^w-1)) (RV.lit w 0))) ->
  0<w -> G 1 (node t) s -> G w (node k) (ext w s).
Proof.
  intros T W [V U]. change (0<=s<2) in V.
  assert (O:G w (RV.lit w (2^w-1)) (2^w-1)).
  { split;[pose proof (Z.pow_pos_nonneg 2 w ltac:(lia) ltac:(lia));lia|reflexivity]. }
  assert (s=0 \/ s=1) as [->| ->] by lia.
  - exact (LoadLogic.mux _ _ H _ _ _ _ _ _ _ false _ _ T W U O (UData.zero d st w W)).
  - exact (LoadLogic.mux _ _ H _ _ _ _ _ _ _ true _ _ T W U O (UData.zero d st w W)).
Qed.
Lemma branch : br x = true -> G 32 UMux.bimm (offset_b x).
Proof.
  intro T. unfold x in T.
  pose proof (source211216 d st H A E) as S.
  pose proof (source211367 d st H A E) as U.
  pose proof (source211480 d st H A E) as V.
  pose proof (source211596 d st H A E) as W. rewrite T in S,U,V,W.
  pose proof (fill 211620 268 522 211216 19 _ ltac:(vm_compute;reflexivity) ltac:(lia) S) as Y.
  exact (join_ok d st 20 12 _ _ _ _ ltac:(lia) ltac:(lia)
    (join_ok d st 19 1 _ _ _ _ ltac:(lia) ltac:(lia) Y S)
    (join_ok d st 7 5 _ _ _ _ ltac:(lia) ltac:(lia)
      (join_ok d st 1 6 _ _ _ _ ltac:(lia) ltac:(lia) U V)
      (join_ok d st 4 1 _ _ _ _ ltac:(lia) ltac:(lia) W (UData.zero d st 1 ltac:(lia))))).
Qed.
Lemma jump : br x = false -> jal x = true -> G 32 UMux.jimm (offset_j x).
Proof.
  intros N T. unfold x in N,T.
  pose proof (source211676 d st H A E) as S.
  pose proof (source211367 d st H A E) as U.
  pose proof (source211729 d st H A E) as V.
  pose proof (source211778 d st H A E) as W.
  rewrite N in U. rewrite T in S,U,V,W.
  pose proof (fill 211802 250 407 211676 11 _ ltac:(vm_compute;reflexivity) ltac:(lia) S) as Y.
  exact (join_ok d st 12 20 _ _ _ _ ltac:(lia) ltac:(lia)
    (join_ok d st 11 1 _ _ _ _ ltac:(lia) ltac:(lia) Y S)
    (join_ok d st 9 11 _ _ _ _ ltac:(lia) ltac:(lia)
      (join_ok d st 8 1 _ _ _ _ ltac:(lia) ltac:(lia) V U)
      (join_ok d st 10 1 _ _ _ _ ltac:(lia) ltac:(lia) W (UData.zero d st 1 ltac:(lia))))).
Qed.
End Run.
End NpcNextDirect.
