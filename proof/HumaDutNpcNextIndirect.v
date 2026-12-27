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
From Huma Require Import HumaDutUMux.
Module NpcNextIndirect.
Definition prefix z := if bitSlice z 11 12 =? 0 then 0 else 1048575.
Definition immediate x := let z := field x 20 12 in parts (prefix z) z 20 12.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st).
Let x := word st 209152.
Lemma same k p n q pq nq t :
  row_at cells p n = Some (assignment k 12 (VExprCond (node q) (part 20 12) (node t))) ->
  located pq nq q 1 -> G 12 (node t) (field x 20 12) -> G 12 (node k) (field x 20 12).
Proof.
  intros T Q U. pose proof (LoadLogic.mux d st H _ _ _ _ _ _ _ _ _ _ T ltac:(lia)
    (tap_bit _ _ H _ _ _ Q) (slice d st H 20 12 ltac:(lia) ltac:(lia) ltac:(lia)) U) as F.
  destruct (flag st q);exact F.
Qed.
Lemma operand : PhysicalGuard.active st -> LoadDecode.accepted st = true ->
  jalr x = true -> G 32 UMux.iimm (immediate x).
Proof.
  intros A E J.
  pose proof (check d st H 209793 158 103 ltac:(vm_compute;reflexivity) ltac:(lia)) as R.
  change (PhysicalGuard.read d st 209793 (jalr x)) in R. rewrite J in R.
  pose proof (LoadLogic.mux d st H 210644 217 158 12 209793 (part 20 12) (RV.lit 12 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) R (slice d st H 20 12 ltac:(lia) ltac:(lia) ltac:(lia))
    (UData.zero d st 12 ltac:(lia))) as X210644.
  pose proof (same 210647 221 678 209231 198 109 210644 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210644) as X210647.
  pose proof (same 210662 246 112 209216 198 108 210647 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210647) as X210662.
  pose proof (same 210667 247 377 209215 198 107 210662 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210662) as X210667.
  pose proof (same 210671 250 405 209204 198 106 210667 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210667) as X210671.
  pose proof (same 210686 251 352 209193 198 105 210671 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210671) as X210686.
  pose proof (same 210691 266 187 209729 198 151 210686 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210686) as X210691.
  pose proof (same 210694 267 729 209726 198 150 210691 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210691) as X210694.
  pose proof (same 210709 268 152 209719 198 149 210694 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210694) as X210709.
  pose proof (same 210715 268 526 209703 198 148 210709 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210709) as X210715.
  pose proof (same 210718 269 643 209702 198 147 210715 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210715) as X210718.
  pose proof (same 210733 270 477 209693 198 146 210718 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210718) as X210733.
  pose proof (same 210738 277 142 209680 198 145 210733 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210733) as X210738.
  pose proof (same 210741 278 704 209679 198 144 210738 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210738) as X210741.
  pose proof (same 210756 279 561 209667 198 143 210741 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210741) as X210756.
  pose proof (same 210761 286 88 209585 198 132 210756 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210756) as X210761.
  pose proof (same 210764 287 148 209569 198 131 210761 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210761) as X210764.
  pose proof (same 210779 288 248 209564 198 130 210764 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210764) as X210779.
  pose proof (same 210784 295 254 209487 198 121 210779 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210779) as X210784.
  pose proof (same 210787 296 573 209472 198 120 210784 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210784) as X210787.
  pose proof (same 210802 298 1105 209471 198 119 210787 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210787) as X210802.
  pose proof (same 210807 302 881 209462 198 118 210802 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210802) as X210807.
  pose proof (same 210810 306 552 209438 198 116 210807 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210807) as X210810.
  pose proof (same 210825 309 322 209427 198 115 210810 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210810) as X210825.
  pose proof (same 210831 318 427 209426 198 114 210825 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210825) as X210831.
  pose proof (same 210834 323 273 209413 198 113 210831 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210831) as X210834.
  pose proof (same 210849 325 538 209404 198 112 210834 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210834) as X210849.
  pose proof (same 210854 330 102 209402 198 111 210849 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210849) as X210854.
  pose proof (same 210857 335 172 209387 198 110 210854 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210854) as X210857.
  pose proof (UData.pair d st H 210873 210883 210895 12 339 654 343 490 346 534 210857 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(lia) A E X210857) as U.
  set (z:=field x 20 12) in *.
  assert (Y:G 20 (node 210915) (prefix z)).
  { split;[unfold prefix;destruct (_ =? _);lia|].
    apply (compute _ _ H 210915 20 348 594 (VExprCond
      (tap_expr 1 (Tap 210895 12 (Some 11) 346 534)) (RV.lit 20 1048575) (RV.lit 20 0)) _
      ltac:(vm_compute;reflexivity)).
    destruct U as [B V].
    pose proof (proj2 (good_tap d st H 1 (Tap 210895 12 (Some 11) 346 534) ltac:(lia)
      ltac:(vm_compute;repeat constructor;discriminate))) as Z0.
    change (rd d st 210895 = value 12 z) in V. rewrite (proj1 (typed _ _ H 346 534 210895 12 ltac:(vm_compute;auto))) in V.
    change (ev d st (tap_expr 1 (Tap 210895 12 (Some 11) 346 534)) = value 1 (bitSlice (word st 210895) 11 12)) in Z0.
    unfold word in Z0. rewrite V in Z0.
    change (ev d st (tap_expr 1 (Tap 210895 12 (Some 11) 346 534)) = value 1 (bitSlice z 11 12)) in Z0.
    unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in Z0. rewrite Z0. unfold prefix.
    pose proof (bitSlice_bounds 11 12 z) as P. change (0<=bitSlice z 11 12<2) in P.
    assert (bitSlice z 11 12=0 \/ bitSlice z 11 12=1) as [->| ->] by lia;reflexivity. }
  exact (join_ok d st 20 12 _ _ _ _ ltac:(lia) ltac:(lia) Y U).
Qed.
End Run.
End NpcNextIndirect.
