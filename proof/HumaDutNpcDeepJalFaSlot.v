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
From Huma Require Import HumaDutDest HumaDutLoadFetch HumaDutEdgeRetire.
From Huma Require Import HumaDutLoadCore HumaDutFetchLine HumaDutRobFlags HumaDutMemoryValid
  HumaDutCsrIrq HumaDutWalkBank2 HumaDutPriority HumaDutPc.
From Huma Require Import HumaDutFetchValid HumaDutWalkBank0 HumaDutWalkBank1.
From Huma Require Import HumaDutReadRoute HumaDutReadTree HumaDutArbBus.
Import LoadLogic.
From Huma Require Import HumaDutWalkNextBare HumaDutWalkNextBareIdle HumaDutStqWrite
  HumaDutPrfEdge HumaDutWalkNextBareMissMux HumaDutWalkNextBareMissStep HumaDutWalkNextBareMissTrace.
Import ArbBus StqWrite WalkMissMux.
From Huma Require Import HumaDutWalkNextBarePhase HumaDutWalkNextBareStop HumaDutWalkNextBareActive.
Import WalkPhase.
From Huma Require Import HumaDutStq HumaDutWalkNextBareLive HumaDutFaCount HumaDutFaFlow HumaDutIqCount HumaDutPtabCount HumaDutMatchDecodeBus.
From Huma Require Import HumaDutCacheLatch HumaDutCacheReply HumaDutCacheCount HumaDutMatchFront HumaDutMatchPipeEdge.
From Huma Require Import HumaDutMatchFtqLogic. Import MatchFront.
Module NpcDeepJalFaSlot.
Lemma slot d st (H:observed d st) (U:routed d st) : flag st 330792=true ->
 flag st 158922=false /\ (flag st 158929=true \/ (flag st 158921=false /\ flag st 261672=true)).
Proof.
 assert (G0:good d st 1 (RV.lit 1 0) (Z.b2z false)) by (split;[cbn;lia|reflexivity]).
 assert (G1:good d st 1 (RV.lit 1 1) (Z.b2z true)) by (split;[cbn;lia|reflexivity]).
 pose proof (tap_bit _ _ H 158922 482 382 ltac:(vm_compute;auto)) as A.
 pose proof (tap_bit _ _ H 158929 485 37 ltac:(vm_compute;auto)) as P.
 assert (F:flag st 330792=(if flag st 158922 then false else flag st 330790)).
 { exact (ReadRoute.bit_value _ _ _ _ (ReadTree.select_bit _ _ H 330792 502 130 158922 (RV.lit 1 0) (node 330790)
    _ false _ ltac:(vm_compute;reflexivity) A G0 (ReadTree.good_bit _ _ _ _ (tap_bit _ _ H 330790 501 455 ltac:(vm_compute;auto))))). }
 rewrite F. destruct (flag st 158922);[discriminate|]. intro X. split;[reflexivity|].
 destruct (flag st 158929) eqn:Y;[now left|right].
 pose proof (tap_bit _ _ H 158921 482 384 ltac:(vm_compute;auto)) as X158921.
 pose proof (tap_bit _ _ H 261672 866 1109 ltac:(vm_compute;auto)) as X261672.
 pose proof (ReadTree.select_bit _ _ H 330785 483 731 158921 (RV.lit 1 0) (node 261672) _ false _ ltac:(vm_compute;reflexivity) X158921 G0 (ReadTree.good_bit _ _ _ _ X261672)) as X330785.

 pose proof (CacheLatch.skip _ _ H U 330786 486 758 158929 381857 8%nat 1261%nat 330785 _ ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) P X330785) as D.
 pose proof (CacheLatch.skip _ _ H U 330787 492 246 158922 381858 8%nat 1262%nat 330786 _ ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) A D) as E.
 pose proof (ReadTree.select_bit _ _ H 330788 500 361 158929 (RV.lit 1 1) (node 330787)
    false true _ ltac:(vm_compute;reflexivity) P G1 (ReadTree.good_bit _ _ _ _ E)) as J.
 pose proof (CacheLatch.skip _ _ H U 330790 501 455 158922 381859 8%nat 1263%nat 330788 _ ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) A J) as K.
 rewrite (ReadRoute.bit_value _ _ _ _ K) in X. destruct (flag st 158921);[discriminate|auto].
Qed.
Lemma pick d st : observed d st -> routed d st -> flag st 330792=true ->
 word st 330793=if FaCount.take st then word st 160228 else word st 261671.
Proof.
 intros H U F. destruct (slot _ _ H U F) as [N R].
 destruct (FaCount.take st) eqn:T.
 - pose proof (proj1 (proj2 (FaFlow.pop _ _ H T))) as X.
   assert (B:flag st 158929=true) by (destruct R as [R|[_ R]];congruence).
   pose proof (tap_bit _ _ H 158929 485 37 ltac:(vm_compute;auto)) as K. rewrite B in K.
   pose proof (tap_bit _ _ H 158922 482 382 ltac:(vm_compute;auto)) as G. rewrite N in G.
   pose proof (PhysicalPc.get d st H 160228 32 105 686 ltac:(vm_compute;auto)) as P.
   pose proof (PhysicalPc.get d st H 261671 32 866 1108 ltac:(vm_compute;auto)) as J.
   pose proof (mux d st H 330783 486 757 32 158929 (node 160228) (node 261671)
    true _ _ ltac:(vm_compute;reflexivity) ltac:(lia) K P J) as A.
   assert (Y:good d st 32 (node 330784) (word st 160228)).
   { split;[exact (proj1 P)|]. apply (compute _ _ H 330784 32 492 245
      (VExprCond (node 158922) (node 381856) (node 330783)) _ ltac:(vm_compute;reflexivity)).
     apply resize_same;[lia|exact (proj1 P)|].
     destruct (U 381856 8%nat 1260%nat ltac:(vm_compute;reflexivity)) as [v V].
     destruct A as [_ E]. unfold ev,node. cbn [evalExpr].
     change (rd d st 330783 = value 32 (word st 160228)) in E.
     unfold PhysicalGuard.read in G. unfold rd in E,V. rewrite G,E,V. reflexivity. }
   exact (MatchFtqBus.same d st _ _ _ (mux d st H 330793 500 360 32 158922 (node 261671) (node 330784)
      false _ _ ltac:(vm_compute;reflexivity) ltac:(lia) G J Y)).
 - destruct (CacheLatch.slot d st H U F) as [_ [D|[_ B]]];[congruence|exact (WalkMissStep.hold _ _ H B U)].
Qed.
End NpcDeepJalFaSlot.
