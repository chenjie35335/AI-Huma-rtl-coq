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
From Huma Require Import HumaDutNpcNextIndirect HumaDutUValue.
From Huma Require Import HumaDutBankRef HumaDutCsrNormalImmediate HumaDutStqWrite HumaDutCsrWrite.
Import NpcNextIndirect.
Local Open Scope Z_scope.
Module CsrPathField.
Definition kind x:=In (LoadHistory.key x) [4211;8307;12403;20595;24691;28787].
Definition lo := tap_expr 12 (Tap 21386 32 (Some 0) 465 217).
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st).
Let x:=word st 209152.
Hypothesis K:kind x.
Lemma extracted : G 12 (node 210854) (field x 20 12).
Proof.
 pose proof (get _ _ H 210807 12 302 881 ltac:(vm_compute;auto)) as X210807.
 pose proof (slice d st H 20 12 ltac:(lia) ltac:(lia) ltac:(lia)) as Word.
 pose proof (NpcNextField.check d st H 209438 116 4211 ltac:(vm_compute;reflexivity) ltac:(lia)) as R0.
 change (PhysicalGuard.read d st 209438 (4211=?LoadHistory.key x)) in R0.
 pose proof (LoadLogic.mux d st H 210810 306 552 12 209438 (part 20 12) (node 210807) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) R0 Word X210807) as X210810.
 pose proof (NpcNextField.check d st H 209427 115 8307 ltac:(vm_compute;reflexivity) ltac:(lia)) as R1.
 change (PhysicalGuard.read d st 209427 (8307=?LoadHistory.key x)) in R1.
 pose proof (LoadLogic.mux d st H 210825 309 322 12 209427 (part 20 12) (node 210810) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) R1 Word X210810) as X210825.
 pose proof (NpcNextField.check d st H 209426 114 12403 ltac:(vm_compute;reflexivity) ltac:(lia)) as R2.
 change (PhysicalGuard.read d st 209426 (12403=?LoadHistory.key x)) in R2.
 pose proof (LoadLogic.mux d st H 210831 318 427 12 209426 (part 20 12) (node 210825) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) R2 Word X210825) as X210831.
 pose proof (NpcNextField.check d st H 209413 113 20595 ltac:(vm_compute;reflexivity) ltac:(lia)) as R3.
 change (PhysicalGuard.read d st 209413 (20595=?LoadHistory.key x)) in R3.
 pose proof (LoadLogic.mux d st H 210834 323 273 12 209413 (part 20 12) (node 210831) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) R3 Word X210831) as X210834.
 pose proof (NpcNextField.check d st H 209404 112 24691 ltac:(vm_compute;reflexivity) ltac:(lia)) as R4.
 change (PhysicalGuard.read d st 209404 (24691=?LoadHistory.key x)) in R4.
 pose proof (LoadLogic.mux d st H 210849 325 538 12 209404 (part 20 12) (node 210834) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) R4 Word X210834) as X210849.
 pose proof (NpcNextField.check d st H 209402 111 28787 ltac:(vm_compute;reflexivity) ltac:(lia)) as R5.
 change (PhysicalGuard.read d st 209402 (28787=?LoadHistory.key x)) in R5.
 pose proof (LoadLogic.mux d st H 210854 330 102 12 209402 (part 20 12) (node 210849) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) R5 Word X210849) as X210854.
 destruct K as [KC|[KC|[KC|[KC|[KC|[KC|[]]]]]]];rewrite <-KC in X210854;exact X210854.
Qed.
Hypothesis A:PhysicalGuard.active st.
Hypothesis E:LoadDecode.accepted st=true.
Lemma extended : G 32 UMux.iimm (immediate x).
Proof.
 pose proof extracted as X210854.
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
Lemma selected : G 32 (node 212412) (immediate x).
Proof.
 pose proof (get _ _ H 212336 32 440 580 ltac:(vm_compute;auto)) as X212336.
 pose proof extended as Word.
 pose proof (NpcNextField.check d st H 209438 116 4211 ltac:(vm_compute;reflexivity) ltac:(lia)) as R0.
 change (PhysicalGuard.read d st 209438 (4211=?LoadHistory.key x)) in R0.
 pose proof (LoadLogic.mux d st H 212348 444 6 32 209438 UMux.iimm (node 212336) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) R0 Word X212336) as X212348.
 pose proof (NpcNextField.check d st H 209427 115 8307 ltac:(vm_compute;reflexivity) ltac:(lia)) as R1.
 change (PhysicalGuard.read d st 209427 (8307=?LoadHistory.key x)) in R1.
 pose proof (LoadLogic.mux d st H 212364 447 406 32 209427 UMux.iimm (node 212348) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) R1 Word X212348) as X212364.
 pose proof (NpcNextField.check d st H 209426 114 12403 ltac:(vm_compute;reflexivity) ltac:(lia)) as R2.
 change (PhysicalGuard.read d st 209426 (12403=?LoadHistory.key x)) in R2.
 pose proof (LoadLogic.mux d st H 212374 451 196 32 209426 UMux.iimm (node 212364) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) R2 Word X212364) as X212374.
 pose proof (NpcNextField.check d st H 209413 113 20595 ltac:(vm_compute;reflexivity) ltac:(lia)) as R3.
 change (PhysicalGuard.read d st 209413 (20595=?LoadHistory.key x)) in R3.
 pose proof (LoadLogic.mux d st H 212388 451 922 32 209413 UMux.iimm (node 212374) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) R3 Word X212374) as X212388.
 pose proof (NpcNextField.check d st H 209404 112 24691 ltac:(vm_compute;reflexivity) ltac:(lia)) as R4.
 change (PhysicalGuard.read d st 209404 (24691=?LoadHistory.key x)) in R4.
 pose proof (LoadLogic.mux d st H 212403 453 2 32 209404 UMux.iimm (node 212388) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) R4 Word X212388) as X212403.
 pose proof (NpcNextField.check d st H 209402 111 28787 ltac:(vm_compute;reflexivity) ltac:(lia)) as R5.
 change (PhysicalGuard.read d st 209402 (28787=?LoadHistory.key x)) in R5.
 pose proof (LoadLogic.mux d st H 212412 455 265 32 209402 UMux.iimm (node 212403) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) R5 Word X212403) as X212412.
 destruct K as [KC|[KC|[KC|[KC|[KC|[KC|[]]]]]]];rewrite <-KC in X212412;exact X212412.
Qed.
Lemma payload : G 12 lo (field x 20 12).
Proof.
 pose proof selected as X212412. pose proof extended as Imm.
 pose proof (LoadLogic.mux d st H 212425 456 867 32 209387 UMux.iimm (node 212412) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit _ _ H 209387 198 110 ltac:(vm_compute;auto)) Imm X212412) as T.
 assert (X212425:G 32 (node 212425) (immediate x)) by (destruct (flag st 209387);exact T).
  pose proof (UData.pair d st H 212440 212451 21386 32 458 369 463 221 465 217 212425 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(lia) A E X212425) as Final.

 pose proof (UValue.pin_value _ _ H 21386 465 217 _ ltac:(vm_compute;auto) (proj2 Final)) as F.
 assert (Q:G 12 lo (StqWrite.cut (word st 21386) 0 12)) by
  exact (good_tap _ _ H 12 (Tap 21386 32 (Some 0) 465 217) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)).
 rewrite F in Q. unfold immediate in Q. cbv zeta in Q.
 rewrite StqWrite.cut_split in Q by lia. change (0<?12) with true in Q. cbn beta iota in Q.
 pose proof (proj1 (slice d st H 20 12 ltac:(lia) ltac:(lia) ltac:(lia))) as B.
 fold x in B. rewrite StqWrite.cut_zero,(Z.mod_small _ _ B) in Q by lia. exact Q.
Qed.
Lemma before : G 12 (node 216442) (field x 20 12).
Proof.
 pose proof (UData.zero d st 12 ltac:(lia)) as X0. pose proof payload as Word.
 pose proof (NpcNextField.check d st H 209438 116 4211 ltac:(vm_compute;reflexivity) ltac:(lia)) as R0.
 change (PhysicalGuard.read d st 209438 (4211=?LoadHistory.key x)) in R0.
 pose proof (LoadLogic.mux d st H 216386 468 2 12 209438 lo (RV.lit 12 0) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) R0 Word X0) as X216386.
 pose proof (NpcNextField.check d st H 209427 115 8307 ltac:(vm_compute;reflexivity) ltac:(lia)) as R1.
 change (PhysicalGuard.read d st 209427 (8307=?LoadHistory.key x)) in R1.
 pose proof (LoadLogic.mux d st H 216396 471 54 12 209427 lo (node 216386) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) R1 Word X216386) as X216396.
 pose proof (NpcNextField.check d st H 209426 114 12403 ltac:(vm_compute;reflexivity) ltac:(lia)) as R2.
 change (PhysicalGuard.read d st 209426 (12403=?LoadHistory.key x)) in R2.
 pose proof (LoadLogic.mux d st H 216406 473 313 12 209426 lo (node 216396) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) R2 Word X216396) as X216406.
 pose proof (NpcNextField.check d st H 209413 113 20595 ltac:(vm_compute;reflexivity) ltac:(lia)) as R3.
 change (PhysicalGuard.read d st 209413 (20595=?LoadHistory.key x)) in R3.
 pose proof (LoadLogic.mux d st H 216421 475 282 12 209413 lo (node 216406) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) R3 Word X216406) as X216421.
 pose proof (NpcNextField.check d st H 209404 112 24691 ltac:(vm_compute;reflexivity) ltac:(lia)) as R4.
 change (PhysicalGuard.read d st 209404 (24691=?LoadHistory.key x)) in R4.
 pose proof (LoadLogic.mux d st H 216431 478 196 12 209404 lo (node 216421) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) R4 Word X216421) as X216431.
 pose proof (NpcNextField.check d st H 209402 111 28787 ltac:(vm_compute;reflexivity) ltac:(lia)) as R5.
 change (PhysicalGuard.read d st 209402 (28787=?LoadHistory.key x)) in R5.
 pose proof (LoadLogic.mux d st H 216442 481 917 12 209402 lo (node 216431) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) R5 Word X216431) as X216442.
 destruct K as [KC|[KC|[KC|[KC|[KC|[KC|[]]]]]]];rewrite <-KC in X216442;exact X216442.
Qed.
Theorem address : word st 216475=bitSlice x 20 32.
Proof.
 pose proof (UData.pair d st H 216450 216465 216475 12 483 60 484 137 486 294 216442 _
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
   ltac:(lia) A E before) as [_ F].
 change (rd d st 216475=value 12 (field x 20 12)) in F.
 rewrite (proj1 (typed _ _ H 486 294 216475 12 ltac:(vm_compute;auto))) in F.
 unfold word at 1. rewrite F. reflexivity.
Qed.
End Run.
End CsrPathField.
