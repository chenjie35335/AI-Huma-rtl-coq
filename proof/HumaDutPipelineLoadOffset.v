From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect.
Import Frame NativeStore Select.
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutLoadCore.

From Huma Require Import HumaDutLoadDecode.
Import LoadLogic.

From Huma Require Import HumaDutPc. Import PhysicalPc.

From Huma Require Import HumaDutUData.
From Huma Require Import HumaDutNpcNextField.
Import NpcNextField.
From Huma Require Import HumaDutUMux.
From Huma Require Import HumaDutNpcNextIndirect.

Module PipelineLoadOffset.
Import NpcNextIndirect.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st).
Let x := word st 209152.
Lemma extracted : PhysicalGuard.active st -> LoadDecode.accepted st=true ->
 LoadDecode.load st=true -> G 32 UMux.iimm (immediate x).
Proof.
 intros A E K.
  pose proof (decode_eq _ _ H 209169 198%nat 102%nat 8227 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209169.
  pose proof (decode_eq _ _ H 209176 198%nat 103%nat 4131 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209176.
  pose proof (decode_eq _ _ H 209190 198%nat 104%nat 35 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209190.
  pose proof (decode_eq _ _ H 209193 198%nat 105%nat 20483 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209193.
  pose proof (decode_eq _ _ H 209204 198%nat 106%nat 16387 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209204.
  pose proof (decode_eq _ _ H 209215 198%nat 107%nat 8195 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209215.
  pose proof (decode_eq _ _ H 209216 198%nat 108%nat 4099 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209216.
  pose proof (decode_eq _ _ H 209231 198%nat 109%nat 3 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209231.
 pose proof (get _ _ H 210644 12 217 158 ltac:(vm_compute;auto)) as X210644.
 pose proof (LoadLogic.mux d st H 210647 221 678 12 209231 (part 20 12) (node 210644) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) X209231 (slice d st H 20 12 ltac:(lia) ltac:(lia) ltac:(lia)) X210644) as X210647.
 pose proof (LoadLogic.mux d st H 210662 246 112 12 209216 (part 20 12) (node 210647) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) X209216 (slice d st H 20 12 ltac:(lia) ltac:(lia) ltac:(lia)) X210647) as X210662.
 pose proof (LoadLogic.mux d st H 210667 247 377 12 209215 (part 20 12) (node 210662) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) X209215 (slice d st H 20 12 ltac:(lia) ltac:(lia) ltac:(lia)) X210662) as X210667.
 pose proof (LoadLogic.mux d st H 210671 250 405 12 209204 (part 20 12) (node 210667) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) X209204 (slice d st H 20 12 ltac:(lia) ltac:(lia) ltac:(lia)) X210667) as X210671.
 pose proof (LoadLogic.mux d st H 210686 251 352 12 209193 (part 20 12) (node 210671) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) X209193 (slice d st H 20 12 ltac:(lia) ltac:(lia) ltac:(lia)) X210671) as X210686.
 assert (Y686:G 12 (node 210686) (field x 20 12)).
 { unfold LoadDecode.load in K. destruct (LoadLogic.hit st 20483),(LoadLogic.hit st 16387),(LoadLogic.hit st 8195),(LoadLogic.hit st 4099),(LoadLogic.hit st 3);try discriminate;exact X210686. }
 clear X210686. rename Y686 into X210686.
 pose proof (NpcNextIndirect.same d st H 210691 266 187 209729 198 151 210686 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210686) as X210691.
 pose proof (NpcNextIndirect.same d st H 210694 267 729 209726 198 150 210691 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210691) as X210694.
 pose proof (NpcNextIndirect.same d st H 210709 268 152 209719 198 149 210694 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210694) as X210709.
 pose proof (NpcNextIndirect.same d st H 210715 268 526 209703 198 148 210709 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210709) as X210715.
 pose proof (NpcNextIndirect.same d st H 210718 269 643 209702 198 147 210715 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210715) as X210718.
 pose proof (NpcNextIndirect.same d st H 210733 270 477 209693 198 146 210718 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210718) as X210733.
 pose proof (NpcNextIndirect.same d st H 210738 277 142 209680 198 145 210733 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210733) as X210738.
 pose proof (NpcNextIndirect.same d st H 210741 278 704 209679 198 144 210738 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210738) as X210741.
 pose proof (NpcNextIndirect.same d st H 210756 279 561 209667 198 143 210741 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210741) as X210756.
 pose proof (NpcNextIndirect.same d st H 210761 286 88 209585 198 132 210756 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210756) as X210761.
 pose proof (NpcNextIndirect.same d st H 210764 287 148 209569 198 131 210761 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210761) as X210764.
 pose proof (NpcNextIndirect.same d st H 210779 288 248 209564 198 130 210764 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210764) as X210779.
 pose proof (NpcNextIndirect.same d st H 210784 295 254 209487 198 121 210779 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210779) as X210784.
 pose proof (NpcNextIndirect.same d st H 210787 296 573 209472 198 120 210784 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210784) as X210787.
 pose proof (NpcNextIndirect.same d st H 210802 298 1105 209471 198 119 210787 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210787) as X210802.
 pose proof (NpcNextIndirect.same d st H 210807 302 881 209462 198 118 210802 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210802) as X210807.
 pose proof (NpcNextIndirect.same d st H 210810 306 552 209438 198 116 210807 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210807) as X210810.
 pose proof (NpcNextIndirect.same d st H 210825 309 322 209427 198 115 210810 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210810) as X210825.
 pose proof (NpcNextIndirect.same d st H 210831 318 427 209426 198 114 210825 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210825) as X210831.
 pose proof (NpcNextIndirect.same d st H 210834 323 273 209413 198 113 210831 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210831) as X210834.
 pose proof (NpcNextIndirect.same d st H 210849 325 538 209404 198 112 210834 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210834) as X210849.
 pose proof (NpcNextIndirect.same d st H 210854 330 102 209402 198 111 210849 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210849) as X210854.
 pose proof (NpcNextIndirect.same d st H 210857 335 172 209387 198 110 210854 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210854) as X210857.

  pose proof (UData.pair d st H 210873 210883 210895 12 339 654 343 490 346 534 210857 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(lia) A E X210857) as U.

  set (z:=field x 20 12) in *.
  assert (Y:G 20 (node 210915) (prefix z)).
  { split;[unfold prefix;destruct (bitSlice z 11 12 =? 0);lia|].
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
  pose proof (join_ok d st 20 12 _ _ _ _ ltac:(lia) ltac:(lia) Y U) as Imm.
 exact Imm.
Qed.
End Run.
End PipelineLoadOffset.
