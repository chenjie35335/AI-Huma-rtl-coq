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
From Huma Require Import HumaDutUpper HumaDutUMux.
Import Upper UMux.
Module NpcNextChain.
Definition control x := x mod 128 = 99 \/ x mod 128 = 103 \/ x mod 128 = 111.
Lemma miss d st (H:observed d st) k n c f :
  row_at cells 198 n = Some (eqn k (test (RV.lit 32 c) (expr f))) ->
  0 <= c < 2^32 -> ~control c -> control (word st 209152) -> PhysicalGuard.read d st k false.
Proof.
  intros T C D A. destruct (mask d st f H) as [x [E X]].
  apply (compute _ _ H _ _ _ _ _ _ T).
  unfold test,ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in E. rewrite E.
  change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z ((c mod 2^32) =? (x mod 2^32))))) =
          value 1 0).
  rewrite (Z.mod_small _ _ C), (proj2 (Z.eqb_neq _ _));[reflexivity|].
  intros ->. apply D. unfold control. rewrite Z.mod_mod_divide by (exists 33554432;reflexivity).
  rewrite X. exact A.
Qed.

Lemma chain d st (H:observed d st) x :
  control (word st 209152) ->
  good d st 32 (node 212031) x -> good d st 32 (node 212425) x.
Proof.
  intros U X212031. destruct (operands _ _ H) as (I & S & B0 & J).
  pose proof (miss d st H 209231 109 3 Code ltac:(vm_compute;reflexivity)
    ltac:(lia) ltac:(intros [B|[B|B]];discriminate B) U) as F209231.
  pose proof (bypass d st H 212046 360 567 209231 212031 iimm x
    ltac:(vm_compute;reflexivity) F209231 I X212031) as X212046.
  pose proof (miss d st H 209216 108 4099 Code ltac:(vm_compute;reflexivity)
    ltac:(lia) ltac:(intros [B|[B|B]];discriminate B) U) as F209216.
  pose proof (bypass d st H 212056 365 168 209216 212046 iimm x
    ltac:(vm_compute;reflexivity) F209216 I X212046) as X212056.
  pose proof (miss d st H 209215 107 8195 Code ltac:(vm_compute;reflexivity)
    ltac:(lia) ltac:(intros [B|[B|B]];discriminate B) U) as F209215.
  pose proof (bypass d st H 212068 378 68 209215 212056 iimm x
    ltac:(vm_compute;reflexivity) F209215 I X212056) as X212068.
  pose proof (miss d st H 209204 106 16387 Code ltac:(vm_compute;reflexivity)
    ltac:(lia) ltac:(intros [B|[B|B]];discriminate B) U) as F209204.
  pose proof (bypass d st H 212083 380 253 209204 212068 iimm x
    ltac:(vm_compute;reflexivity) F209204 I X212068) as X212083.
  pose proof (miss d st H 209193 105 20483 Code ltac:(vm_compute;reflexivity)
    ltac:(lia) ltac:(intros [B|[B|B]];discriminate B) U) as F209193.
  pose proof (bypass d st H 212094 381 628 209193 212083 iimm x
    ltac:(vm_compute;reflexivity) F209193 I X212083) as X212094.
  pose proof (miss d st H 209190 104 35 Code ltac:(vm_compute;reflexivity)
    ltac:(lia) ltac:(intros [B|[B|B]];discriminate B) U) as F209190.
  pose proof (bypass d st H 212107 383 796 209190 212094 simm x
    ltac:(vm_compute;reflexivity) F209190 S X212094) as X212107.
  pose proof (miss d st H 209176 103 4131 Code ltac:(vm_compute;reflexivity)
    ltac:(lia) ltac:(intros [B|[B|B]];discriminate B) U) as F209176.
  pose proof (bypass d st H 212120 384 1210 209176 212107 simm x
    ltac:(vm_compute;reflexivity) F209176 S X212107) as X212120.
  pose proof (miss d st H 209169 102 8227 Code ltac:(vm_compute;reflexivity)
    ltac:(lia) ltac:(intros [B|[B|B]];discriminate B) U) as F209169.
  pose proof (bypass d st H 212132 387 235 209169 212120 simm x
    ltac:(vm_compute;reflexivity) F209169 S X212120) as X212132.
  pose proof (miss d st H 209729 151 19 Code ltac:(vm_compute;reflexivity)
    ltac:(lia) ltac:(intros [B|[B|B]];discriminate B) U) as F209729.
  pose proof (bypass d st H 212147 389 118 209729 212132 iimm x
    ltac:(vm_compute;reflexivity) F209729 I X212132) as X212147.
  pose proof (miss d st H 209726 150 8211 Code ltac:(vm_compute;reflexivity)
    ltac:(lia) ltac:(intros [B|[B|B]];discriminate B) U) as F209726.
  pose proof (bypass d st H 212158 391 713 209726 212147 iimm x
    ltac:(vm_compute;reflexivity) F209726 I X212147) as X212158.
  pose proof (miss d st H 209719 149 12307 Code ltac:(vm_compute;reflexivity)
    ltac:(lia) ltac:(intros [B|[B|B]];discriminate B) U) as F209719.
  pose proof (bypass d st H 212170 393 131 209719 212158 iimm x
    ltac:(vm_compute;reflexivity) F209719 I X212158) as X212170.
  pose proof (miss d st H 209703 148 16403 Code ltac:(vm_compute;reflexivity)
    ltac:(lia) ltac:(intros [B|[B|B]];discriminate B) U) as F209703.
  pose proof (bypass d st H 212184 399 227 209703 212170 iimm x
    ltac:(vm_compute;reflexivity) F209703 I X212170) as X212184.
  pose proof (miss d st H 209702 147 24595 Code ltac:(vm_compute;reflexivity)
    ltac:(lia) ltac:(intros [B|[B|B]];discriminate B) U) as F209702.
  pose proof (bypass d st H 212196 403 366 209702 212184 iimm x
    ltac:(vm_compute;reflexivity) F209702 I X212184) as X212196.
  pose proof (miss d st H 209693 146 28691 Code ltac:(vm_compute;reflexivity)
    ltac:(lia) ltac:(intros [B|[B|B]];discriminate B) U) as F209693.
  pose proof (bypass d st H 212209 406 656 209693 212196 iimm x
    ltac:(vm_compute;reflexivity) F209693 I X212196) as X212209.
  pose proof (miss d st H 209680 145 4115 Rtype ltac:(vm_compute;reflexivity)
    ltac:(lia) ltac:(intros [B|[B|B]];discriminate B) U) as F209680.
  pose proof (bypass d st H 212223 413 5 209680 212209 iimm x
    ltac:(vm_compute;reflexivity) F209680 I X212209) as X212223.
  pose proof (miss d st H 209679 144 20499 Rtype ltac:(vm_compute;reflexivity)
    ltac:(lia) ltac:(intros [B|[B|B]];discriminate B) U) as F209679.
  pose proof (bypass d st H 212233 415 858 209679 212223 iimm x
    ltac:(vm_compute;reflexivity) F209679 I X212223) as X212233.
  pose proof (miss d st H 209667 143 1073762323 Rtype ltac:(vm_compute;reflexivity)
    ltac:(lia) ltac:(intros [B|[B|B]];discriminate B) U) as F209667.
  pose proof (bypass d st H 212247 417 192 209667 212233 iimm x
    ltac:(vm_compute;reflexivity) F209667 I X212233) as X212247.
  pose proof (miss d st H 209585 132 15 Code ltac:(vm_compute;reflexivity)
    ltac:(lia) ltac:(intros [B|[B|B]];discriminate B) U) as F209585.
  pose proof (bypass d st H 212261 419 83 209585 212247 iimm x
    ltac:(vm_compute;reflexivity) F209585 I X212247) as X212261.
  pose proof (miss d st H 209569 131 115 Full ltac:(vm_compute;reflexivity)
    ltac:(lia) ltac:(intros [B|[B|B]];discriminate B) U) as F209569.
  pose proof (bypass d st H 212271 424 8 209569 212261 iimm x
    ltac:(vm_compute;reflexivity) F209569 I X212261) as X212271.
  pose proof (miss d st H 209564 130 1048691 Full ltac:(vm_compute;reflexivity)
    ltac:(lia) ltac:(intros [B|[B|B]];discriminate B) U) as F209564.
  pose proof (bypass d st H 212286 427 709 209564 212271 iimm x
    ltac:(vm_compute;reflexivity) F209564 I X212271) as X212286.
  pose proof (miss d st H 209487 121 270532723 Full ltac:(vm_compute;reflexivity)
    ltac:(lia) ltac:(intros [B|[B|B]];discriminate B) U) as F209487.
  pose proof (bypass d st H 212298 431 489 209487 212286 iimm x
    ltac:(vm_compute;reflexivity) F209487 I X212286) as X212298.
  pose proof (miss d st H 209472 120 807403635 Full ltac:(vm_compute;reflexivity)
    ltac:(lia) ltac:(intros [B|[B|B]];discriminate B) U) as F209472.
  pose proof (bypass d st H 212309 433 653 209472 212298 iimm x
    ltac:(vm_compute;reflexivity) F209472 I X212298) as X212309.
  pose proof (miss d st H 209471 119 2065694835 Full ltac:(vm_compute;reflexivity)
    ltac:(lia) ltac:(intros [B|[B|B]];discriminate B) U) as F209471.
  pose proof (bypass d st H 212325 436 941 209471 212309 iimm x
    ltac:(vm_compute;reflexivity) F209471 I X212309) as X212325.
  pose proof (miss d st H 209462 118 273678451 Full ltac:(vm_compute;reflexivity)
    ltac:(lia) ltac:(intros [B|[B|B]];discriminate B) U) as F209462.
  pose proof (bypass d st H 212336 440 580 209462 212325 iimm x
    ltac:(vm_compute;reflexivity) F209462 I X212325) as X212336.
  pose proof (miss d st H 209438 116 4211 Code ltac:(vm_compute;reflexivity)
    ltac:(lia) ltac:(intros [B|[B|B]];discriminate B) U) as F209438.
  pose proof (bypass d st H 212348 444 6 209438 212336 iimm x
    ltac:(vm_compute;reflexivity) F209438 I X212336) as X212348.
  pose proof (miss d st H 209427 115 8307 Code ltac:(vm_compute;reflexivity)
    ltac:(lia) ltac:(intros [B|[B|B]];discriminate B) U) as F209427.
  pose proof (bypass d st H 212364 447 406 209427 212348 iimm x
    ltac:(vm_compute;reflexivity) F209427 I X212348) as X212364.
  pose proof (miss d st H 209426 114 12403 Code ltac:(vm_compute;reflexivity)
    ltac:(lia) ltac:(intros [B|[B|B]];discriminate B) U) as F209426.
  pose proof (bypass d st H 212374 451 196 209426 212364 iimm x
    ltac:(vm_compute;reflexivity) F209426 I X212364) as X212374.
  pose proof (miss d st H 209413 113 20595 Code ltac:(vm_compute;reflexivity)
    ltac:(lia) ltac:(intros [B|[B|B]];discriminate B) U) as F209413.
  pose proof (bypass d st H 212388 451 922 209413 212374 iimm x
    ltac:(vm_compute;reflexivity) F209413 I X212374) as X212388.
  pose proof (miss d st H 209404 112 24691 Code ltac:(vm_compute;reflexivity)
    ltac:(lia) ltac:(intros [B|[B|B]];discriminate B) U) as F209404.
  pose proof (bypass d st H 212403 453 2 209404 212388 iimm x
    ltac:(vm_compute;reflexivity) F209404 I X212388) as X212403.
  pose proof (miss d st H 209402 111 28787 Code ltac:(vm_compute;reflexivity)
    ltac:(lia) ltac:(intros [B|[B|B]];discriminate B) U) as F209402.
  pose proof (bypass d st H 212412 455 265 209402 212403 iimm x
    ltac:(vm_compute;reflexivity) F209402 I X212403) as X212412.
  pose proof (miss d st H 209387 110 4111 Code ltac:(vm_compute;reflexivity)
    ltac:(lia) ltac:(intros [B|[B|B]];discriminate B) U) as F209387.
  pose proof (bypass d st H 212425 456 867 209387 212412 iimm x
    ltac:(vm_compute;reflexivity) F209387 I X212412) as X212425.

  exact X212425.
Qed.
End NpcNextChain.
