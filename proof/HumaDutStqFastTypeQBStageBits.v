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
Module StqFastTypeQBStageBits.
Import StqFastTypeQBStage StqFastTypeQBTransfer StqFastTypeQBClear.
Definition ticket st i k := Z.testbit (word st (id (new_decode i))) k.
Definition dec st i k := Z.testbit (word st (id (saved_decode i))) k.
Section Current.
Context {d st} (H:observed d st).
Lemma inverted k : 0<=k<32 -> Z.testbit (word st 53181) k=negb (cleared st k).
Proof.
 intro I.
 pose proof (PhysicalPc.get d st H 236992 32 849 1020 ltac:(vm_compute;auto)) as A.
 exact (ExLoadBits.drive d st H (ReadZero.L 53181 5 881) 32
  (ExLoadBits.invert (RV.resize 32 (node 236992))) _ ltac:(lia) ltac:(vm_compute;reflexivity)
   (ExLoadBits.inverted _ _ _ _ _ (ExLoadBits.sized d st 32 _ _ ltac:(lia)
       (ExLoadBits.from_good d st 32 (node 236992) _ A))) k I).
Qed.
Lemma gate x e a k : drives x 32 (VExprBinOp VBinBAnd e (op clear)) ->
 Select.good d st 32 e a -> 0<=k<32 ->
 Z.testbit (word st (id x)) k=Z.testbit a k && negb (cleared st k).
Proof.
 intros T A K. rewrite <-inverted by lia.
 exact (ExLoadBits.drive d st H x 32 _ _ ltac:(lia) T
 (ExLoadBits.conjunction d st 32 _ _ _ _ (ExLoadBits.from_good d st 32 _ _ A)
 (ExLoadBits.from_good d st 32 (op clear) _ (PhysicalPc.get d st H 53181 32 5 881 ltac:(vm_compute;auto)))) k K).
Qed.
Lemma selected i k : (i<8)%nat -> 0<=k<32 ->
 Z.testbit (word st (id (muxed i))) k=
 (if take_decode st then ticket st i k else dec st i k) && negb (cleared st k).
Proof.
 intros I K. destruct (pins i I) as (_&_&_&_&_&_&M&_&_&P&_).
 rewrite (gate _ _ _ k M (good_tap _ _ H 32 _ ltac:(lia) P) K).
 change (pick st 32 (tapped i)) with (cut (word st (output_key i)) 27 32).
 rewrite (decoded_field d st i H I). destruct (take_decode st);reflexivity.
Qed.
Lemma chosen i k : (i<8)%nat -> 0<=k<32 ->
 Z.testbit (cut (word st (id (dest (rename_stage i)))) 21 32) k=
 (if take_rename st then dec st i k else StqFastTypeQBDispatch.dep st i k) && negb (cleared st k).
Proof.
 intros I K. destruct (pins i I) as (_&_&_&_&_&J&_&X&Y&_&_&P&Q&_).
 rewrite (renamed_field d st i H I). destruct (take_rename st).
 - exact (gate _ _ _ k X (PhysicalPc.get d st H _ _ _ _ P) K).
 - unfold StqFastTypeQBDispatch.dep. rewrite <-J.
   exact (gate _ _ _ k Y (PhysicalPc.get d st H _ _ _ _ Q) K).
Qed.
End Current.
End StqFastTypeQBStageBits.
