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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
Import LoadLogic.
From Huma Require Import HumaDutNpcFault.
Module FaultVector.
Import NpcFault.
Section Circuit.
Variables d st : State.
Hypothesis H : observed d st.
Lemma clear :
 word st 213766=0 ->
 word st 213686=0 ->
 word st 224154=0 ->
 word st 214139=0 ->
 word st 214080=0 ->
 word st 214000=0 ->
 word st 213889=0 ->
 word st 213830=0 ->
 word st 224209=0 ->
 word st 224069=0 ->
 word st 224101=0 ->
 word st 215646=0 ->
 word st 99521=0.
Proof.
 intros F213766 F213686 F224154 F214139 F214080 F214000 F213889 F213830 F224209 F224069 F224101 F215646.
 assert (Blit:ev d st (RV.lit 1 0)=value 1 0) by reflexivity.
 pose proof (proj2 (pin d st H 213766 830 389 ltac:(vm_compute;auto))) as B213766. rewrite F213766 in B213766.
 pose proof (proj2 (pin d st H 213686 830 388 ltac:(vm_compute;auto))) as B213686. rewrite F213686 in B213686.
 pose proof (proj2 (pin d st H 224154 190 106 ltac:(vm_compute;auto))) as B224154. rewrite F224154 in B224154.
 pose proof (proj2 (pin d st H 214139 247 369 ltac:(vm_compute;auto))) as B214139. rewrite F214139 in B214139.
 pose proof (proj2 (pin d st H 214080 247 368 ltac:(vm_compute;auto))) as B214080. rewrite F214080 in B214080.
 pose proof (proj2 (pin d st H 214000 247 367 ltac:(vm_compute;auto))) as B214000. rewrite F214000 in B214000.
 pose proof (proj2 (pin d st H 213889 828 788 ltac:(vm_compute;auto))) as B213889. rewrite F213889 in B213889.
 pose proof (proj2 (pin d st H 213830 828 787 ltac:(vm_compute;auto))) as B213830. rewrite F213830 in B213830.
 pose proof (proj2 (pin d st H 224209 246 101 ltac:(vm_compute;auto))) as B224209. rewrite F224209 in B224209.
 pose proof (proj2 (pin d st H 224069 824 595 ltac:(vm_compute;auto))) as B224069. rewrite F224069 in B224069.
 pose proof (proj2 (pin d st H 224101 193 304 ltac:(vm_compute;auto))) as B224101. rewrite F224101 in B224101.
 pose proof (proj2 (pin d st H 215646 831 154 ltac:(vm_compute;auto))) as B215646. rewrite F215646 in B215646.
 pose proof (Pack.evaluate_join d st 1 _ _ 0 0 ltac:(lia) B213766 Blit) as T1_0.
 pose proof (Pack.evaluate_join d st 1 _ _ 0 0 ltac:(lia) B213686 B224154) as T1_2.
 pose proof (Pack.evaluate_join d st 1 _ _ 0 0 ltac:(lia) B214139 Blit) as T1_4.
 pose proof (Pack.evaluate_join d st 1 _ _ 0 0 ltac:(lia) B214080 B214000) as T1_6.
 pose proof (Pack.evaluate_join d st 1 _ _ 0 0 ltac:(lia) Blit B213889) as T1_8.
 pose proof (Pack.evaluate_join d st 1 _ _ 0 0 ltac:(lia) Blit B213830) as T1_10.
 pose proof (Pack.evaluate_join d st 1 _ _ 0 0 ltac:(lia) B224209 B224069) as T1_12.
 pose proof (Pack.evaluate_join d st 1 _ _ 0 0 ltac:(lia) B224101 B215646) as T1_14.
 pose proof (Pack.evaluate_join d st 2 _ _ 0 0 ltac:(lia) T1_0 T1_2) as T2_0.
 pose proof (Pack.evaluate_join d st 2 _ _ 0 0 ltac:(lia) T1_4 T1_6) as T2_2.
 pose proof (Pack.evaluate_join d st 2 _ _ 0 0 ltac:(lia) T1_8 T1_10) as T2_4.
 pose proof (Pack.evaluate_join d st 2 _ _ 0 0 ltac:(lia) T1_12 T1_14) as T2_6.
 pose proof (Pack.evaluate_join d st 4 _ _ 0 0 ltac:(lia) T2_0 T2_2) as T4_0.
 pose proof (Pack.evaluate_join d st 4 _ _ 0 0 ltac:(lia) T2_4 T2_6) as T4_2.
 pose proof (Pack.evaluate_join d st 8 _ _ 0 0 ltac:(lia) T4_0 T4_2) as T8_0.
 change (ev d st (join 16 8 hi lo) = value 16 0) in T8_0.
 assert (V:rd d st 99521=value 1 0).
 { apply (compute _ _ H 99521 1 831 429 (VExprUniOp VUniOr (join 16 8 hi lo)) _
      ltac:(vm_compute;reflexivity)).
   unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in T8_0. rewrite T8_0. reflexivity. }
 rewrite (proj2 (get _ _ H 99521 1 831 429 ltac:(vm_compute;auto))) in V.
 injection V. auto.
Qed.
End Circuit.
End FaultVector.
