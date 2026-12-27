From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutPc.
Import Bus Pack.

From Huma Require Import HumaDutLoadCore.

From Huma Require Import HumaDutMatchFtqLogic.
Import LoadLogic MatchFtqBus.
From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutPclenFifoRead.
Import PclenFifoRead.
From Huma Require Import HumaDutStq.

From Huma Require Import HumaDutMatchFront.

From Huma Require Import HumaDutNpcDeepJalFifoBits HumaDutNpcDeepJalFifoEdge
 HumaDutNpcDeepJalFifoMux.

From Huma Require Import HumaDutNpcDeepRelay.
Module NpcDeepJalFifoBase.
Import MatchFront NpcDeepJalFifoBits NpcDeepJalFifoMux.
Definition fetch st:=StqWrite.cut (word st 172939) 206 32.
Definition incoming:=Tap 172939 846 (Some 206) 310 114.
Lemma base init env s j u : DutTrace.legal init env s j -> transfer s j=Sent u ->
 word (cycle s j) 173327=fetch (cycle s u) /\
 (flag (cycle s j) 158769=true \/ StqWrite.cut (word (cycle s j) 173307) 256 1=0).
Proof.
 intros L T. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
 pose proof (same d (cycle s j) _ _ _ (LoadLogic.mux d (cycle s j) H 173327 318 769 32 158769
   (tap_expr 32 incoming) (tap_expr 32 (fifo 479)) _ _ _ ltac:(vm_compute;reflexivity)
   ltac:(lia) (tap_bit d _ H 158769 122 240 ltac:(vm_compute;auto))
   (good_tap d _ H 32 incoming ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate))
   (good_tap d _ H 32 (fifo 479) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)))) as E.
 fold (cycle s j) in E. unfold transfer in T. rewrite E. destruct (flag (cycle s j) 158769);[inversion T;split;[reflexivity|auto]|].
 destruct (PclenFifoRead.read d (cycle s j) H U) as [Q R].
 change (StqWrite.cut (word (cycle s j) 173307) 479 32=fetch (cycle s u) /\
    (false=true \/ StqWrite.cut (word (cycle s j) 173307) 256 1=0)). rewrite R.
 pose proof (NpcDeepJalFifoEdge.sent init env s j (head (cycle s j)) u 313 806 _
   L Q ltac:(lia) ltac:(lia) ltac:(lia) addresses T) as Y.
 change (StqWrite.cut (entry (cycle s j) (head (cycle s j))) 313 806=StqWrite.cut (word (cycle s u) 172939) 40 806) in Y.
 pose proof (NpcDeepJalFifoEdge.sent init env s j (head (cycle s j)) u 256 9 _
    L Q ltac:(lia) ltac:(lia) ltac:(lia) splitword T) as Z.
 split.
 - unfold fetch. rewrite <- (NpcDeepRelay.sub _ 313 806 479 32 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)),Y.
   exact (NpcDeepRelay.sub _ 40 806 206 32 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 - right. rewrite <- (NpcDeepRelay.sub _ 256 9 256 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)),Z. reflexivity.
Qed.
Lemma first_pc init env s j u : DutTrace.legal init env s j -> transfer s j=Sent u ->
 word (cycle s j) 173464=fetch (cycle s u).
Proof.
 intros L T. destruct (base _ _ _ _ _ L T) as [M F].
 destruct (Frame.at_edge _ _ _ _ L) as [d H]. set (st:=cycle s j) in *.
 pose proof (same d st _ _ _ (LoadLogic.mux d st H 173464 330 425 32 158769
   (tap_expr 32 incoming) (node 173463) _ _ _ ltac:(vm_compute;reflexivity)
   ltac:(lia) (tap_bit d st H 158769 122 240 ltac:(vm_compute;auto))
   (good_tap d st H 32 incoming ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate))
   (PhysicalPc.get d st H 173463 32 325 869 ltac:(vm_compute;auto)))) as E.
 rewrite E. unfold transfer in T. fold st in T. destruct (flag st 158769) eqn:B;[injection T as E0;subst u;reflexivity|].
 destruct F as [F|F];[discriminate|].
 pose proof (proj2 (good_tap d st H 1 (fifo 256) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate))) as V.
 change (ev d st (tap_expr 1 (fifo 256))=value 1 (StqWrite.cut (word st 173307) 256 1)) in V. rewrite F in V.
 destruct (PhysicalPc.get d st H 173327 32 318 769 ltac:(vm_compute;auto)) as [X A].
 pose proof (proj2 (PhysicalPc.get d st H 173462 32 323 601 ltac:(vm_compute;auto))) as D.
 rewrite <-M. apply (same d st 173463 32). split;[exact X|].
 apply (compute d st H 173463 32 325 869 (VExprCond (tap_expr 1 (fifo 256)) (node 173462) (node 173327)) _ ltac:(vm_compute;reflexivity)).
 apply Pack.resize_same;[lia|exact X|]. unfold ev. cbn [evalExpr]. fold (ev d st). rewrite V.
 unfold ev,node. cbn [evalExpr]. unfold rd in A,D. rewrite D,A. reflexivity.
Qed.
End NpcDeepJalFifoBase.
