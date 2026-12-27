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
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqView HumaDutMatchFtqLatch
  HumaDutMatchFtqLogic HumaDutMatchFtqMask HumaDutMatchFtqEdge HumaDutStqPack HumaDutLoadCore.
Import MatchFtq MatchFtqBus MatchFtqMask MatchFtqEdge.
From Huma Require Import HumaDutMatchDiagTrace HumaDutStq.
Import StqPack LoadLogic MatchFtq.
From Huma Require Import HumaDutCsrIrq HumaDutRobDoneGrant HumaDutMatchFront HumaDutMatchF2B HumaDutMatchF2BMask HumaDutMatchF2BRead HumaDutMatchF2BEdge HumaDutMatchHold HumaDutMatchSource.
From Huma Require Import HumaDutFrontCount HumaDutMatchDecodeBus.
From Huma Require Import HumaDutFrontCountEdge HumaDutPtabCount.
Module PtabCountEdge.
Import PtabCount MatchDecodeBus.
Lemma transition init env s j :
 DutTrace.legal init env s (S j) ->
 let st:=fst (s j) in let nxt:=fst (s (S j)) in
 size nxt=(if powered (env j) then count st else 0) /\
 read_ptr nxt=(if powered (env j) then hd st else 0) /\
 write_ptr nxt=(if powered (env j) then tl st else 0).
Proof.
 intros L st nxt. destruct (reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H B]].
 destruct (outputs_ok _ _ H) as (U & V & W).
 destruct (DutEdge.at_edge _ _ _ _ L) as [e [G Y]].
 split.
 - refine (eq_trans _ (FrontCountEdge.reset_mux _ _ 277546 131 146 5 172952 _ _ H ltac:(lia) ltac:(vm_compute;reflexivity) B U ltac:(auto))).
   exact (Capture.capture _ _ _ G Y 5 (Tap 268346 5 None 871 1083) (Tap 277546 5 None 131 146) ltac:(vm_compute;repeat constructor;discriminate)).
 - split.
   + refine (eq_trans _ (FrontCountEdge.reset_mux _ _ 277548 133 565 4 172956 _ _ H ltac:(lia) ltac:(vm_compute;reflexivity) B V ltac:(auto))).
     exact (Capture.capture _ _ _ G Y 4 (Tap 268363 4 None 871 1100) (Tap 277548 4 None 133 565) ltac:(vm_compute;repeat constructor;discriminate)).

   + refine (eq_trans _ (FrontCountEdge.reset_mux _ _ 277547 119 270 4 172954 _ _ H ltac:(lia) ltac:(vm_compute;reflexivity) B W ltac:(auto))).
     exact (Capture.capture _ _ _ G Y 4 (Tap 268364 4 None 871 1101) (Tap 277547 4 None 119 270) ltac:(vm_compute;repeat constructor;discriminate)).
Qed.
End PtabCountEdge.
