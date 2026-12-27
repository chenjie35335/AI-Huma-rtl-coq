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
From Huma Require Import HumaDutFrame HumaDutSelect.
Import Frame Select.
From Huma Require Import HumaDutBus.
Import Bus.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.
From Huma Require Import HumaDutLoadDecode HumaDutLoadAddress HumaDutUValue HumaDutNpcNextStep HumaDutSeqCompare HumaDutPc.
From Huma Require Import HumaDutPc. Import PhysicalPc.

From Huma Require Import HumaDutUData.

From Huma Require Import HumaDutUMux.
From Huma Require Import HumaDutNpcNextIndirect HumaDutUValue.

From Huma Require Import HumaDutAddImmediate.
From Huma Require Import HumaDutPipelineLoadOffset.
Module PipelineDataLoad.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Local Notation G := (good d st).
Lemma route : PhysicalGuard.active st -> LoadDecode.accepted st=true -> LoadDecode.load st=true -> LoadAddress.va st=word st 212477.
Proof.
  intros [A _] E L. apply andb_true_iff in E as [D R]. apply negb_true_iff in D.
  assert (X104581 : B 104581 true) by
    exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) A).
  pose proof (tap_bit _ _ H 208728 160%nat 14%nat ltac:(vm_compute;auto)) as X208728.
  pose proof (tap_bit _ _ H 209125 191%nat 81%nat ltac:(vm_compute;auto)) as X209125.
  rewrite D in X208728. rewrite R in X209125.
  pose proof (PhysicalPc.get _ _ H 212477 32 826 343 ltac:(vm_compute;auto)) as V.
  assert (Z0:G 32 (RV.lit 32 0) 0) by (split;[lia|reflexivity]).
  pose proof (decode_eq _ _ H 209169 198%nat 102%nat 8227 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209169.
  pose proof (decode_eq _ _ H 209176 198%nat 103%nat 4131 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209176.
  pose proof (decode_eq _ _ H 209190 198%nat 104%nat 35 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209190.
  pose proof (decode_eq _ _ H 209193 198%nat 105%nat 20483 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209193.
  pose proof (decode_eq _ _ H 209204 198%nat 106%nat 16387 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209204.
  pose proof (decode_eq _ _ H 209215 198%nat 107%nat 8195 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209215.
  pose proof (decode_eq _ _ H 209216 198%nat 108%nat 4099 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209216.
  pose proof (decode_eq _ _ H 209231 198%nat 109%nat 3 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209231.
  pose proof (LoadLogic.mux _ _ H 212488 826 490 32 209231 (node 212477) (RV.lit 32 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209231 V Z0) as M212488.
  pose proof (LoadLogic.mux _ _ H 212501 826 621 32 209216 (node 212477) (node 212488) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209216 V M212488) as M212501.
  pose proof (LoadLogic.mux _ _ H 212514 826 739 32 209215 (node 212477) (node 212501) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209215 V M212501) as M212514.
  pose proof (LoadLogic.mux _ _ H 212525 827 3 32 209204 (node 212477) (node 212514) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209204 V M212514) as M212525.
  pose proof (LoadLogic.mux _ _ H 212540 827 147 32 209193 (node 212477) (node 212525) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209193 V M212525) as M212540.
  pose proof (LoadLogic.mux _ _ H 212551 827 289 32 209190 (node 212477) (node 212540) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209190 V M212540) as M212551.
  pose proof (LoadLogic.mux _ _ H 212563 827 428 32 209176 (node 212477) (node 212551) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209176 V M212551) as M212563.
  pose proof (LoadLogic.mux _ _ H 212577 827 565 32 209169 (node 212477) (node 212563) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209169 V M212563) as M212577.
  pose proof (LoadLogic.mux _ _ H 212588 827 669 32 209125 (node 212577) (RV.lit 32 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X209125 M212577 Z0) as M212588.
  pose proof (LoadLogic.mux _ _ H 212601 827 772 32 104581 (node 212588) (RV.lit 32 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X104581 M212588 Z0) as M212601.
  pose proof (LoadLogic.mux _ _ H 212615 827 875 32 208728 (RV.lit 32 0) (node 212601) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) X208728 Z0 M212601) as M212615.
  unfold LoadAddress.va. rewrite (UValue.pin_value _ _ H 212615 827 875 _ ltac:(vm_compute;auto) (proj2 M212615)).
  unfold LoadDecode.load in L. unfold hit in L |- *.
  generalize L. generalize (decode st mod 2^32). intros q Y.
  rewrite !orb_true_iff,!Z.eqb_eq in Y. destruct Y as [<-|[<-|[<-|[<-| <-]]]];reflexivity.
Qed.
End Circuit.
Import NpcNextIndirect.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st).
Let x := word st 209152.
Lemma bus : PhysicalGuard.active st -> LoadDecode.accepted st=true -> LoadDecode.load st=true ->
 word st 21386=immediate x.
Proof.
 intros A E K. assert (F:LoadDecode.store st=false).
 { destruct (LoadDecode.store st) eqn:J;[rewrite (LoadDecode.exclusive _ J) in K;discriminate|reflexivity]. }
 pose proof (PipelineLoadOffset.extracted d st H A E K) as Imm.
  pose proof (decode_eq _ _ H 209169 198%nat 102%nat 8227 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209169.
  pose proof (decode_eq _ _ H 209176 198%nat 103%nat 4131 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209176.
  pose proof (decode_eq _ _ H 209190 198%nat 104%nat 35 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209190.
  pose proof (decode_eq _ _ H 209193 198%nat 105%nat 20483 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209193.
  pose proof (decode_eq _ _ H 209204 198%nat 106%nat 16387 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209204.
  pose proof (decode_eq _ _ H 209215 198%nat 107%nat 8195 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209215.
  pose proof (decode_eq _ _ H 209216 198%nat 108%nat 4099 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209216.
  pose proof (decode_eq _ _ H 209231 198%nat 109%nat 3 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209231.
 pose proof (get _ _ H 212031 32 360 135 ltac:(vm_compute;auto)) as X212031.
 pose proof (LoadLogic.mux d st H 212046 360 567 32 209231 UMux.iimm (node 212031) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) X209231 Imm X212031) as X212046.
 pose proof (LoadLogic.mux d st H 212056 365 168 32 209216 UMux.iimm (node 212046) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) X209216 Imm X212046) as X212056.
 pose proof (LoadLogic.mux d st H 212068 378 68 32 209215 UMux.iimm (node 212056) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) X209215 Imm X212056) as X212068.
 pose proof (LoadLogic.mux d st H 212083 380 253 32 209204 UMux.iimm (node 212068) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) X209204 Imm X212068) as X212083.
 pose proof (LoadLogic.mux d st H 212094 381 628 32 209193 UMux.iimm (node 212083) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) X209193 Imm X212083) as X212094.
 assert (Y094:G 32 (node 212094) (immediate x)).
 { unfold LoadDecode.load in K. destruct (LoadLogic.hit st 20483);[exact X212094|].
   destruct (LoadLogic.hit st 16387);[exact X212094|]. destruct (LoadLogic.hit st 8195);[exact X212094|].
   destruct (LoadLogic.hit st 4099);[exact X212094|]. destruct (LoadLogic.hit st 3);[exact X212094|discriminate]. }
 clear X212094. rename Y094 into X212094.
 unfold LoadDecode.store in F. rewrite !orb_false_iff in F. destruct F as [U [V W]].
 rewrite U in X209169. rewrite V in X209176. rewrite W in X209190.
 pose proof (proj1 (proj2 (UMux.operands d st H))) as Available.
 pose proof (UMux.bypass d st H 212107 383 796 209190 212094 UMux.simm _
  ltac:(vm_compute;reflexivity) X209190 Available X212094) as X212107.
 pose proof (UMux.bypass d st H 212120 384 1210 209176 212107 UMux.simm _
  ltac:(vm_compute;reflexivity) X209176 Available X212107) as X212120.
 pose proof (UMux.bypass d st H 212132 387 235 209169 212120 UMux.simm _
  ltac:(vm_compute;reflexivity) X209169 Available X212120) as X212132.
 pose proof (AddImmediate.fan d st H 212147 389 118 209729 151 212132 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212132) as X212147.
 pose proof (AddImmediate.fan d st H 212158 391 713 209726 150 212147 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212147) as X212158.
 pose proof (AddImmediate.fan d st H 212170 393 131 209719 149 212158 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212158) as X212170.
 pose proof (AddImmediate.fan d st H 212184 399 227 209703 148 212170 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212170) as X212184.
 pose proof (AddImmediate.fan d st H 212196 403 366 209702 147 212184 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212184) as X212196.
 pose proof (AddImmediate.fan d st H 212209 406 656 209693 146 212196 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212196) as X212209.
 pose proof (AddImmediate.fan d st H 212223 413 5 209680 145 212209 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212209) as X212223.
 pose proof (AddImmediate.fan d st H 212233 415 858 209679 144 212223 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212223) as X212233.
 pose proof (AddImmediate.fan d st H 212247 417 192 209667 143 212233 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212233) as X212247.
 pose proof (AddImmediate.fan d st H 212261 419 83 209585 132 212247 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212247) as X212261.
 pose proof (AddImmediate.fan d st H 212271 424 8 209569 131 212261 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212261) as X212271.
 pose proof (AddImmediate.fan d st H 212286 427 709 209564 130 212271 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212271) as X212286.
 pose proof (AddImmediate.fan d st H 212298 431 489 209487 121 212286 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212286) as X212298.
 pose proof (AddImmediate.fan d st H 212309 433 653 209472 120 212298 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212298) as X212309.
 pose proof (AddImmediate.fan d st H 212325 436 941 209471 119 212309 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212309) as X212325.
 pose proof (AddImmediate.fan d st H 212336 440 580 209462 118 212325 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212325) as X212336.
 pose proof (AddImmediate.fan d st H 212348 444 6 209438 116 212336 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212336) as X212348.
 pose proof (AddImmediate.fan d st H 212364 447 406 209427 115 212348 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212348) as X212364.
 pose proof (AddImmediate.fan d st H 212374 451 196 209426 114 212364 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212364) as X212374.
 pose proof (AddImmediate.fan d st H 212388 451 922 209413 113 212374 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212374) as X212388.
 pose proof (AddImmediate.fan d st H 212403 453 2 209404 112 212388 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212388) as X212403.
 pose proof (AddImmediate.fan d st H 212412 455 265 209402 111 212403 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212403) as X212412.
 pose proof (AddImmediate.fan d st H 212425 456 867 209387 110 212412 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) Imm X212412) as X212425.

  pose proof (UData.pair d st H 212440 212451 21386 32 458 369 463 221 465 217 212425 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(lia) A E X212425) as Final.
  exact (UValue.pin_value _ _ H 21386 465 217 _ ltac:(vm_compute;auto) (proj2 Final)).
Qed.
End Run.
End PipelineDataLoad.
