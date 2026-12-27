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
From Huma Require Import HumaDutWbRobEnqueue HumaDutPipelineAdjacentFlag HumaDutRobDoneCapacity HumaDutRobDoneOccupancy.
Module PipelineAdjacentTag.
Import RobAdvance RobEnqueue.
Lemma combine f x y n :
 0<=x -> 0<=y -> x+y<256 -> n=(x+y) mod 128 ->
 ((f+x/128) mod 2 + (x mod 128+y)/128) mod 2 * 128 + n=(f*128+x+y) mod 256.
Proof.
 intros X Y B N. rewrite Z.add_mod_idemp_l by lia.
 set (u:=f+x/128+(x mod 128+y)/128).
 assert (M:0<=u mod 2 *128+n<256) by (pose proof (Z.mod_pos_bound u 2 ltac:(lia));
   pose proof (Z.mod_pos_bound (x+y) 128 ltac:(lia));lia).
 assert (K:(x mod 128+y) mod 128=n) by (rewrite Z.add_mod_idemp_l by lia;lia).
 assert (Q:f*128+x+y=(u mod 2 * 128+n)+(u/2)*256).
 { pose proof (Z.div_mod u 2 ltac:(lia)).
   pose proof (Z.div_mod (x mod 128+y) 128 ltac:(lia)).
   pose proof (Z.div_mod x 128 ltac:(lia)). unfold u in *. lia. }
 rewrite Q,Z.mod_add,(Z.mod_small _ _ M) by lia. reflexivity.
Qed.
Theorem tag d st n m : observed d st -> RobCapacity.valid st -> RobCapacity.bounded st ->
 WbRobEnqueue.targets st n m ->
 snd (LdOwnerOrigin.assigned st m)*128+Z.of_nat n =
 (ext st + (Done.count st+rank st m)) mod 256.
Proof.
 intros H V B [A T].
 pose proof (proj1 (position d st H m A)) as P.
 destruct (good_tap d st H 7 (Tap 260315 7 None 865 1256) ltac:(lia) ltac:(vm_compute;auto)) as [X W].
 change (0<=RobCursor.head st<128) in X.
 pose proof (RobDispatch.plus d st H (RobDispatch.cat7 (node 260315)) (node 256600) _ _ 58661 10 1076
    ltac:(vm_compute;reflexivity) (RobDispatch.widen d st _ _ (good_tap d st H 7 (Tap 260315 7 None 865 1256)
      ltac:(lia) ltac:(vm_compute;auto))) (Done.count_value _ _ H)) as D.
 assert (E:word st 58661=(RobCursor.head st+Done.count st) mod 256).
 { unfold word at 1. rewrite (WbBase.observed_pin _ _ _ _ _ (proj2 D)). reflexivity. }
 rewrite (PipelineAdjacentFlag.assigned _ _ H _ (proj1 A)),E,(PipelineAdjacentWord.actual _ _ H _ (proj1 A)).
 rewrite (RobDispatch.actual _ _ H _ (proj1 A)) in T.
 rewrite <-(rank_value _ _ H _ A) in T |- *.
 unfold RobCapacity.valid in V. unfold RobCapacity.bounded in B.
 unfold RobDispatch.tail,ext. rewrite (Z.mod_small (RobCursor.head st+Done.count st) 256) by lia.
 rewrite (Z.mod_small ((RobCursor.head st+Done.count st) mod 128+rank st m) 256) by
    (pose proof (Z.mod_pos_bound (RobCursor.head st+Done.count st) 128 ltac:(lia));lia).
 rewrite <-Z.add_assoc,(Z.add_assoc (RobCursor.head st) (Done.count st) (rank st m)).
 rewrite Z.add_assoc in T.
 replace (word st 260316*128+(RobCursor.head st+Done.count st+rank st m))
   with (word st 260316*128+(RobCursor.head st+Done.count st)+rank st m) by lia.
 apply combine;lia.
Qed.
End PipelineAdjacentTag.
