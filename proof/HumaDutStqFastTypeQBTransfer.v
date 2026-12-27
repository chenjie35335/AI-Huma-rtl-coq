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
Module StqFastTypeQBTransfer.
Import StqFastTypeQBStage.
Lemma field d st w a b ctl s o x y :
 observed d st -> 0<w -> 0<=o -> o+32<=w ->
 PhysicalGuard.read d st ctl (flag st ctl) -> correct w a b ctl s ->
 seek (fresh s) o 32=Some (id x,0) -> seek (stale s) o 32=Some (id y,0) ->
 atwidth x 32 -> atwidth y 32 ->
 cut (word st (id (dest s))) o 32 = if flag st ctl then word st (id x) else word st (id y).
Proof.
 intros H W O J G [[A [B [C [F K]]]] [T U]] R S P Q.
 pose proof (evaluate _ _ _ H T) as X. rewrite B in X.
 pose proof (evaluate _ _ _ H U) as Y. rewrite C in Y.
 pose proof (MatchFtqBus.same _ _ _ _ _
    (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ A W G X Y)) as E.
 rewrite E. destruct (flag st ctl).
 - rewrite (extract st _ o 32 _ _ T O ltac:(lia) ltac:(lia) R).
   unfold cut. rewrite (StqWrite.cut_zero _ 32 ltac:(lia)). exact (Z.mod_small _ _ (proj1 (PhysicalPc.get d st H _ _ _ _ P))).
 - rewrite (extract st _ o 32 _ _ U O ltac:(lia) ltac:(lia) S).
   unfold cut. rewrite (StqWrite.cut_zero _ 32 ltac:(lia)). exact (Z.mod_small _ _ (proj1 (PhysicalPc.get d st H _ _ _ _ Q))).
Qed.
Lemma decoded_field d st i : observed d st -> (i<8)%nat ->
 cut (word st (output_key i)) 27 32 =
 word st (id (if take_decode st then new_decode i else saved_decode i)).
Proof.
 intros H I. destruct (pins i I) as (_&_&X&Y&_&_&_&_&_&_&A&B&_).
 pose proof (proj1 (Forall_forall _ _) MatchDecode.certified_all _ (@nth_In stage i MatchDecode.stages MatchDecode.s0 I)) as V.
 unfold output_key,decode_stage,MatchDecode.port,take_decode.
 rewrite (field d st 178 146 122 177216 _ 27 _ _ H ltac:(lia) ltac:(lia) ltac:(lia)
  (LoadLogic.tap_bit d st H 177216 538 121 ltac:(vm_compute;auto)) V X Y A B).
 destruct (flag st 177216);reflexivity.
Qed.
Lemma renamed_field d st i : observed d st -> (i<8)%nat ->
 cut (word st (id (dest (rename_stage i)))) 21 32 =
 word st (id (if take_rename st then new_rename i else held_rename i)).
Proof.
 intros H I. destruct (pins i I) as (X&Y&_&_&_&_&_&A&B&_).
 pose proof (proj1 (Forall_forall _ _) MatchRename.certified_all _ (@nth_In stage i MatchRename.stages MatchRename.s0 I)) as V.
 unfold rename_stage,MatchRename.port,take_rename.
 rewrite (field d st 212 180 118 223849 _ 21 _ _ H ltac:(lia) ltac:(lia) ltac:(lia)
  (LoadLogic.tap_bit d st H 223849 453 15 ltac:(vm_compute;auto)) V X Y (ReadZero.width_of _ _ _ A) (ReadZero.width_of _ _ _ B)).
 destruct (flag st 223849);reflexivity.
Qed.
End StqFastTypeQBTransfer.
