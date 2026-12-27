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
From Huma Require Import HumaDutNpcNextIndirect HumaDutUValue HumaDutNpcNextStep.
From Huma Require Import HumaDutShiftLookup HumaDutShiftRef HumaDutNoWrite.
Module AddImmediate.
Import NpcNextIndirect.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st).
Let x := word st 209152.
Lemma fan k p n q nq t y :
 row_at cells p n=Some (assignment k 32 (VExprCond (node q) UMux.iimm (node t))) ->
 located 198 nq q 1 -> G 32 UMux.iimm y -> G 32 (node t) y -> G 32 (node k) y.
Proof.
 intros D L I X. pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ D ltac:(lia)
  (tap_bit _ _ H _ _ _ L) I X) as R. destruct (flag st q);exact R.
Qed.
Definition supported op := op=19 \/ op=8211 \/ op=12307 \/ op=16403 \/ op=24595 \/ op=28691.
Lemma all_immediates : PhysicalGuard.active st -> LoadDecode.accepted st=true ->
 (supported (LoadHistory.key x) \/ exists c, ShiftRef.encoding x true c) -> word st 21386=immediate x.
Proof.
 intros A E K.
 pose proof (check d st H 209729 151 19 ltac:(vm_compute;reflexivity) ltac:(lia)) as R0.
 change (PhysicalGuard.read d st 209729 (19 =? LoadHistory.key x)) in R0.
 pose proof (check d st H 209726 150 8211 ltac:(vm_compute;reflexivity) ltac:(lia)) as R1.
 change (PhysicalGuard.read d st 209726 (8211 =? LoadHistory.key x)) in R1.
 pose proof (check d st H 209719 149 12307 ltac:(vm_compute;reflexivity) ltac:(lia)) as R2.
 change (PhysicalGuard.read d st 209719 (12307 =? LoadHistory.key x)) in R2.
 pose proof (check d st H 209703 148 16403 ltac:(vm_compute;reflexivity) ltac:(lia)) as R3.
 change (PhysicalGuard.read d st 209703 (16403 =? LoadHistory.key x)) in R3.
 pose proof (check d st H 209702 147 24595 ltac:(vm_compute;reflexivity) ltac:(lia)) as R4.
 change (PhysicalGuard.read d st 209702 (24595 =? LoadHistory.key x)) in R4.
 pose proof (check d st H 209693 146 28691 ltac:(vm_compute;reflexivity) ltac:(lia)) as R5.
 change (PhysicalGuard.read d st 209693 (28691 =? LoadHistory.key x)) in R5.
 pose proof (get _ _ H 210686 12 251 352 ltac:(vm_compute;auto)) as X210686.
 pose proof (LoadLogic.mux d st H 210691 266 187 12 209729 (part 20 12) (node 210686) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) R0 (slice d st H 20 12 ltac:(lia) ltac:(lia) ltac:(lia)) X210686) as X210691.
 pose proof (LoadLogic.mux d st H 210694 267 729 12 209726 (part 20 12) (node 210691) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) R1 (slice d st H 20 12 ltac:(lia) ltac:(lia) ltac:(lia)) X210691) as X210694.
 pose proof (LoadLogic.mux d st H 210709 268 152 12 209719 (part 20 12) (node 210694) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) R2 (slice d st H 20 12 ltac:(lia) ltac:(lia) ltac:(lia)) X210694) as X210709.
 pose proof (LoadLogic.mux d st H 210715 268 526 12 209703 (part 20 12) (node 210709) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) R3 (slice d st H 20 12 ltac:(lia) ltac:(lia) ltac:(lia)) X210709) as X210715.
 pose proof (LoadLogic.mux d st H 210718 269 643 12 209702 (part 20 12) (node 210715) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) R4 (slice d st H 20 12 ltac:(lia) ltac:(lia) ltac:(lia)) X210715) as X210718.
 pose proof (LoadLogic.mux d st H 210733 270 477 12 209693 (part 20 12) (node 210718) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) R5 (slice d st H 20 12 ltac:(lia) ltac:(lia) ltac:(lia)) X210718) as U210733.
 pose proof (LoadLogic.mux d st H 210738 277 142 12 209680 (part 20 12) (node 210733) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit _ _ H 209680 198 145 ltac:(vm_compute;auto))
   (slice d st H 20 12 ltac:(lia) ltac:(lia) ltac:(lia)) U210733) as U210738.
 pose proof (LoadLogic.mux d st H 210741 278 704 12 209679 (part 20 12) (node 210738) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit _ _ H 209679 198 144 ltac:(vm_compute;auto))
   (slice d st H 20 12 ltac:(lia) ltac:(lia) ltac:(lia)) U210738) as U210741.
 pose proof (LoadLogic.mux d st H 210756 279 561 12 209667 (part 20 12) (node 210741) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit _ _ H 209667 198 143 ltac:(vm_compute;auto))
   (slice d st H 20 12 ltac:(lia) ltac:(lia) ltac:(lia)) U210741) as U210756.
 assert (X210756:G 12 (node 210756) (field x 20 12)).
 { destruct K as [K|[c Enc]].
   - assert (B:G 12 (node 210733) (field x 20 12)).
     { destruct K as [K1|[K1|[K1|[K1|[K1|K1]]]]];rewrite K1 in U210733;exact U210733. }

  pose proof (NpcNextIndirect.same d st H 210738 277 142 209680 198 145 210733 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) B) as X210738.
  pose proof (NpcNextIndirect.same d st H 210741 278 704 209679 198 144 210738 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210738) as X210741.
  pose proof (NpcNextIndirect.same d st H 210756 279 561 209667 198 143 210741 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X210741) as X210756. exact X210756.
   - pose proof (ShiftLookup.hit _ _ _ H Enc) as T.
     destruct c;cbn [ShiftLookup.comparator NoWrite.pin] in T;rewrite T in U210756;
       destruct (flag st 209667),(flag st 209679);exact U210756. }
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
 pose proof (get _ _ H 212132 32 387 235 ltac:(vm_compute;auto)) as X212132.
 pose proof (LoadLogic.mux d st H 212147 389 118 32 209729 UMux.iimm (node 212132) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) R0 Imm X212132) as X212147.
 pose proof (LoadLogic.mux d st H 212158 391 713 32 209726 UMux.iimm (node 212147) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) R1 Imm X212147) as X212158.
 pose proof (LoadLogic.mux d st H 212170 393 131 32 209719 UMux.iimm (node 212158) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) R2 Imm X212158) as X212170.
 pose proof (LoadLogic.mux d st H 212184 399 227 32 209703 UMux.iimm (node 212170) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) R3 Imm X212170) as X212184.
 pose proof (LoadLogic.mux d st H 212196 403 366 32 209702 UMux.iimm (node 212184) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) R4 Imm X212184) as X212196.
 pose proof (LoadLogic.mux d st H 212209 406 656 32 209693 UMux.iimm (node 212196) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) R5 Imm X212196) as U212209.
 pose proof (LoadLogic.mux d st H 212223 413 5 32 209680 UMux.iimm (node 212209) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit _ _ H 209680 198 145 ltac:(vm_compute;auto))
   Imm U212209) as U212223.
 pose proof (LoadLogic.mux d st H 212233 415 858 32 209679 UMux.iimm (node 212223) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit _ _ H 209679 198 144 ltac:(vm_compute;auto))
   Imm U212223) as U212233.
 pose proof (LoadLogic.mux d st H 212247 417 192 32 209667 UMux.iimm (node 212233) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit _ _ H 209667 198 143 ltac:(vm_compute;auto))
   Imm U212233) as U212247.
 assert (X212247:G 32 (node 212247) (immediate x)).
 { destruct K as [K|[c Enc]].
   - assert (B:G 32 (node 212209) (immediate x)).
     { destruct K as [K1|[K1|[K1|[K1|[K1|K1]]]]];rewrite K1 in U212209;exact U212209. }

  pose proof (fan 212223 413 5 209680 145 212209 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm B) as X212223.
  pose proof (fan 212233 415 858 209679 144 212223 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212223) as X212233.
  pose proof (fan 212247 417 192 209667 143 212233 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212233) as X212247. exact X212247.
   - pose proof (ShiftLookup.hit _ _ _ H Enc) as T.
     destruct c;cbn [ShiftLookup.comparator NoWrite.pin] in T;rewrite T in U212247;
       destruct (flag st 209667),(flag st 209679);exact U212247. }
  pose proof (fan 212261 419 83 209585 132 212247 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212247) as X212261.
  pose proof (fan 212271 424 8 209569 131 212261 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212261) as X212271.
  pose proof (fan 212286 427 709 209564 130 212271 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212271) as X212286.
  pose proof (fan 212298 431 489 209487 121 212286 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212286) as X212298.
  pose proof (fan 212309 433 653 209472 120 212298 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212298) as X212309.
  pose proof (fan 212325 436 941 209471 119 212309 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212309) as X212325.
  pose proof (fan 212336 440 580 209462 118 212325 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212325) as X212336.
  pose proof (fan 212348 444 6 209438 116 212336 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212336) as X212348.
  pose proof (fan 212364 447 406 209427 115 212348 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212348) as X212364.
  pose proof (fan 212374 451 196 209426 114 212364 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212364) as X212374.
  pose proof (fan 212388 451 922 209413 113 212374 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212374) as X212388.
  pose proof (fan 212403 453 2 209404 112 212388 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212388) as X212403.
  pose proof (fan 212412 455 265 209402 111 212403 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212403) as X212412.
  pose proof (fan 212425 456 867 209387 110 212412 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212412) as X212425.
  pose proof (UData.pair d st H 212440 212451 21386 32 458 369 463 221 465 217 212425 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(lia) A E X212425) as Final.
  exact (UValue.pin_value _ _ H 21386 465 217 _ ltac:(vm_compute;auto) (proj2 Final)).
Qed.
Lemma extended : PhysicalGuard.active st -> LoadDecode.accepted st=true ->
 supported (LoadHistory.key x) -> word st 21386=immediate x.
Proof. intros A E K. exact (all_immediates A E (or_introl K)). Qed.
Lemma immediate_value : PhysicalGuard.active st -> LoadDecode.accepted st=true ->
 LoadHistory.key x=19 -> word st 21386=immediate x.
Proof. intros A E K. exact (extended A E (or_introl K)). Qed.
End Run.
End AddImmediate.

