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
Module StqFastTypeQBEdge.
Import StqFastTypeQBStage StqFastTypeQBStageBits StqFastTypeQBClear.
Lemma decode start env s j i k : DutTrace.legal start env s (S j) ->
 (i<8)%nat -> 0<=k<32 ->
 let st:=fst (s j) in dec (fst (s (S j))) i k =
 if powered (env j) then
 (if take_decode st then ticket st i k else dec st i k) && negb (cleared st k)
 else false.
Proof.
 intros L I K st. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (pins i I) as (_&_&_&_&B&_&M&_&_&_&_&_&_&D&_).
 pose proof (Capture.capture _ _ _ H U _ _ _ D) as F.
 change (word (fst (s (S j))) (id (saved_decode i))=cut (word st 330486) (off i) 32) in F.
 unfold dec at 1. rewrite F.
 destruct (reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [q [G R]]. fold st in G,R.
 pose proof (evaluate q st bus G checked_bus) as E. rewrite width_bus in E.
 rewrite (mask _ _ _ _ _ _ _ _ _ G R bus_eq ltac:(lia) E).
 destruct (powered _).
 - rewrite (extract st bus (off i) 32 _ _ checked_bus ltac:(unfold off;lia)
    ltac:(lia) ltac:(rewrite width_bus;unfold off;lia) B).
   unfold cut. rewrite (StqWrite.cut_zero _ 32 ltac:(lia)), (Z.mod_small _ _
     (proj1 (PhysicalPc.get q st G _ _ _ _ (ReadZero.width_of _ _ _ M)))).
   exact (selected G i k I K).
 - unfold cut,StqWrite.cut,bitSlice. now rewrite Z.shiftr_0_l,Z.land_0_l,Z.bits_0.
Qed.
Lemma rename start env s j i k : DutTrace.legal start env s (S j) ->
 (i<8)%nat -> 0<=k<32 ->
 let st:=fst (s j) in StqFastTypeQBDispatch.dep (fst (s (S j))) i k =
 if powered (env j) then
 (if take_rename st then dec st i k else StqFastTypeQBDispatch.dep st i k) && negb (cleared st k)
 else false.
Proof.
 intros L I K st. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (pins i I) as (_&_&_&_&_&J&_&_&_&_&_&_&_&_&D).
 pose proof (Capture.capture _ _ _ H U _ _ _ D) as F.
 change (word (fst (s (S j))) (id (saved_rename i))=cut (word st (in_key i)) 21 32) in F.
 unfold StqFastTypeQBDispatch.dep at 1. rewrite <-J,F.
 destruct (reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [q [G R]]. fold st in G,R.
 destruct (certified i I) as (_&_&_&_&_&_&_&_&T&B).
 rewrite (mask _ _ _ _ _ _ _ _ _ G R T ltac:(lia) (PhysicalPc.get q st G _ _ _ _ B)).
 destruct (powered _);[exact (chosen G i k I K)|apply Z.bits_0].
Qed.
End StqFastTypeQBEdge.
