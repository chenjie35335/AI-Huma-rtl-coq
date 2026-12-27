From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchTree HumaDutMatchExtract HumaDutMatchPipe HumaDutMatchRename HumaDutMatchDecode
  HumaDutMatchFtqLogic HumaDutLoadCore HumaDutMatchLatch HumaDutMatchDispatch HumaDutStqWrite.
Import MatchTree MatchExtract MatchPipe LoadLogic.
From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchReplay.
Import MatchDecodeBus MatchReplay.
From Huma Require Import HumaDutMatchPipeEdge HumaDutStq HumaDutExLoadBits HumaDutStqFastTypeQBMatrix HumaDutStqFastTypeQBClear HumaDutStqFastTypeQBDispatch.
From Huma Require Import HumaDutStqFastTypeQBStage .
From Huma Require Import HumaDutStqFastTypeQBTransfer .
From Huma Require Import HumaDutStqFastTypeQBStageBits .
From Huma Require Import HumaDutStqFastTypeQBEdge HumaDutStqFastTypeQBTrace.
From Huma Require Import HumaDutStqFastTypeQBTime .
From Huma Require Import HumaDutStqFastTypeQBPrefix HumaDutReadRoute.
From Huma Require Import HumaDutStqFastTypeQBPack .
From Huma Require Import HumaDutStqFastTypeQBNow .
From Huma Require Import HumaDutStqFastTypeQBNowEdge HumaDutReclaim HumaDutStqFastTypeQBOrigin.
Module StqFastTypeQBFire.
Import ExLoadBits StqFastTypeQBPack StqFastTypeQBPrefix StqFastTypeQBNow StqFastTypeQBOrigin.
Definition dup2 x:=join 2 1 x x.
Definition dup8 x:=let y:=dup2 x in let z:=join 4 2 y y in join 8 4 z z.
Definition dup32 x:=let y:=dup8 x in let z:=join 16 8 y y in join 32 16 z z.
Definition send i:=tap_expr 1 (Tap 158736 8 (Some (Z.of_nat i)) 642 665).
Section Circuit.
Context {d st} (H:observed d st).
Lemma fill32 e b : ev d st e=value 1 (Z.b2z b) -> models d st 32 (dup32 e) (fun _=>b).
Proof.
 intro A.
 pose proof (join_value d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) A A) as B.
 pose proof (join_value d st 2 2 _ _ _ _ ltac:(lia) ltac:(lia) B B) as C.
 pose proof (join_value d st 4 4 _ _ _ _ ltac:(lia) ltac:(lia) C C) as D.
 pose proof (join_value d st 8 8 _ _ _ _ ltac:(lia) ltac:(lia) D D) as E.
 pose proof (join_value d st 16 16 _ _ _ _ ltac:(lia) ltac:(lia) E E) as F.
 exists (if b then Z.ones 32 else 0). split;[destruct b;exact F|].
 intros k K. destruct b;[apply Z.ones_spec_low;lia|apply Z.bits_0].
Qed.
Definition fire st:=take_decode st && negb (flag st 89879) && negb (flag st 236994).
Lemma gate : models d st 8 (dup8 (node 158735)) (fun _=>fire st).
Proof.
 pose proof (gate_neg d st H 158911 288 206 89879 _ ltac:(vm_compute;reflexivity)
   (tap_bit d st H 89879 287 110 ltac:(vm_compute;auto))) as U.
 pose proof (gate_neg d st H 158734 3 665 236994 _ ltac:(vm_compute;reflexivity)
   (tap_bit d st H 236994 849 1022 ltac:(vm_compute;auto))) as V.
 pose proof (gate_and d st H 158733 539 692 177216 158911 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit d st H 177216 538 121 ltac:(vm_compute;auto)) U) as T.
 pose proof (gate_and d st H 158735 541 38 158733 158734 _ _ ltac:(vm_compute;reflexivity) T V) as W.
 change (ev d st (node 158735)=value 1 (Z.b2z (fire st))) in W.
 pose proof (join_value d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) W W) as B.
 pose proof (join_value d st 2 2 _ _ _ _ ltac:(lia) ltac:(lia) B B) as C.
 pose proof (join_value d st 4 4 _ _ _ _ ltac:(lia) ltac:(lia) C C) as D.
 exists (if fire st then Z.ones 8 else 0). split;[destruct (fire st);exact D|].
 intros k K. destruct (fire st);[apply Z.ones_spec_low;lia|apply Z.bits_0].
Qed.
Lemma sent i : (i<8)%nat ->
 ev d st (send i)=value 1 (Z.b2z (lane st i && fire st)).
Proof.
 intro I.
 pose proof (drive d st H (ReadZero.L 158736 642 665) 8 (both group (dup8 (node 158735))) _
  ltac:(lia) ltac:(vm_compute;reflexivity)
  (conjunction d st 8 _ _ _ _ (pack H) gate) (Z.of_nat i) ltac:(lia)) as B.
 change (test (word st 158736) (Z.of_nat i)=lane st (Z.to_nat (Z.of_nat i)) && fire st) in B. rewrite Nat2Z.id in B. rewrite <- B. unfold test.
 assert (P:proper 1 (Tap 158736 8 (Some (Z.of_nat i)) 642 665)) by
  (split;[vm_compute;auto|cbn;lia]).
 destruct (good_tap d st H 1 _ ltac:(lia) P) as [R T].
 change (0<=bitSlice (word st 158736) (Z.of_nat i) (Z.of_nat i+1)<2) in R.
 change (ev d st (send i)=value 1 (Z.b2z (Z.testbit (word st 158736) (Z.of_nat i)))).
 rewrite <- Reclaim.extract by lia.
 destruct (Z.eq_dec (bitSlice (word st 158736) (Z.of_nat i) (Z.of_nat i+1)) 1) as [A|A].
 - rewrite A. change (ev d st (send i)=value 1 (bitSlice (word st 158736) (Z.of_nat i) (Z.of_nat i+1))) in T.
   rewrite A in T. exact T.
 - assert (E:bitSlice (word st 158736) (Z.of_nat i) (Z.of_nat i+1)=0) by lia.
   rewrite E. change (ev d st (send i)=value 1 (bitSlice (word st 158736) (Z.of_nat i) (Z.of_nat i+1))) in T.
   rewrite E in T. exact T.
Qed.
End Circuit.
End StqFastTypeQBFire.
