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
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneTally HumaDutRobDoneFree HumaDutRobDoneCursor
 HumaDutWbBase.
From Huma Require Import HumaDutRobDoneDispatch HumaDutRobDoneEnqueue.
From Huma Require Import HumaDutPipelineAdjacentWord HumaDutMatchDispatch HumaDutLdOwnerOrigin HumaDutRobDoneAdvance.
Module PipelineAdjacentFlag.
Import RobDispatch RobAdvance.
Section Net.
Variables d st:State.
Hypothesis H: observed d st.
Lemma xor_bit k p n f u i v z w :
 row_at cells p n = Some (assignment k 1 (VExprBinOp VBinBXor (node f) (tap_expr 1 (Tap i 8 (Some 7) z w)))) ->
 located u v f 1 -> located z w i 8 ->
 word st k=(word st f + word st i/128) mod 2.
Proof.
 intros T F I.
 destruct (good_tap d st H 1 (Tap f 1 None u v) ltac:(lia) (conj F eq_refl)) as [X A].
 destruct (good_tap d st H 1 (Tap i 8 (Some 7) z w) ltac:(lia)
   ltac:(split;[exact I|cbn [offset size];lia])) as [Y B].
 pose proof (proj1 (good_tap d st H 8 (Tap i 8 None z w) ltac:(lia) (conj I eq_refl))) as Z.
 change (0<=word st f<2) in X. change (0<=word st i<256) in Z.
 assert (Q:0<=word st i/128<2) by (split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia).
 assert (V:rd d st k=value 1 ((word st f+word st i/128) mod 2)).
 { apply (compute _ _ H _ _ _ _ _ _ T). unfold ev,RV.resize,RV.cast. cbn [evalExpr].
   change (ev d st (node f)=value 1 (word st f)) in A. unfold ev in A,B. rewrite A,B.
   change (pick st 1 (Tap i 8 (Some 7) z w)) with (bitSlice (word st i) 7 8).

   rewrite bitSlice_alt by lia. unfold bitSlice'.
   change (word st i/2^7 mod 2^(8-7)) with (word st i/128 mod 2).
   rewrite (Z.mod_small _ _ Q).

   assert (A0:word st f=0 \/ word st f=1) by lia.
   assert (B0:word st i/128=0 \/ word st i/128=1) by lia.
   destruct A0 as [A0|A0];destruct B0 as [B0|B0];rewrite A0,B0;reflexivity. }
 unfold word at 1. now rewrite (WbBase.observed_pin d st _ _ _ V).
Qed.
Lemma assigned i : (i<8)%nat ->
 snd (LdOwnerOrigin.assigned st i) =
 ((word st 260316 + word st 58661/128) mod 2 + word st (nth i destination 0)/128) mod 2.
Proof.
 intro I.
 pose proof (xor_bit 58662 42 136 260316 865 58661 1257 10 1076
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto)) as X.
 rewrite <-X.
 assert (B:Bus.pick st 1 (MatchDispatch.f15 (LdOwnerOrigin.decode i)) =
   (word st 58662 + word st (nth i destination 0)/128) mod 2).
 { destruct i as [|i];[exact (xor_bit 220568 94 940 58662 42 220567 136 42 137 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto))|].
   destruct i as [|i];[exact (xor_bit 220573 102 745 58662 42 220571 136 67 427 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto))|].
   destruct i as [|i];[exact (xor_bit 220577 107 149 58662 42 220576 136 102 746 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto))|].
   destruct i as [|i];[exact (xor_bit 220581 113 105 58662 42 220580 136 107 150 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto))|].
   destruct i as [|i];[exact (xor_bit 220586 117 560 58662 42 220585 136 113 106 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto))|].
   destruct i as [|i];[exact (xor_bit 220590 120 259 58662 42 220589 136 117 561 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto))|].
   destruct i as [|i];[exact (xor_bit 220595 123 586 58662 42 220593 136 120 260 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto))|].
   destruct i as [|i];[exact (xor_bit 220599 129 42 58662 42 220598 136 123 587 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto))|]. lia. }
 unfold LdOwnerOrigin.assigned. cbn [snd]. rewrite B,Z.mod_mod by lia. reflexivity.
Qed.
End Net.
End PipelineAdjacentFlag.
