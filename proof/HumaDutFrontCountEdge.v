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
Module FrontCountEdge.
Import FrontCount MatchDecodeBus.
Lemma reset_mux d st k p n w a b x : observed d st -> 0<w ->
 row_at cells p n=Some (assignment k w (VExprCond (node 2) (node a) (RV.lit w 0))) ->
 PhysicalGuard.read d st 2 b -> good d st w (node a) x -> (w=3 \/ w=4 \/ w=5) ->
 word st k=if b then x else 0.
Proof.
 intros H W T B A D. apply (same d st k w).
 apply (mux _ _ H _ _ _ _ _ _ _ _ _ _ T W B A).
 destruct D as [-> | [-> | ->]];split;try lia;reflexivity.
Qed.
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
 - refine (eq_trans _ (reset_mux _ _ 276705 156 308 4 173317 _ _ H ltac:(lia) ltac:(vm_compute;reflexivity) B U ltac:(auto))).
   exact (Capture.capture _ _ _ G Y 4 (Tap 268327 4 None 871 1064) (Tap 276705 4 None 156 308) ltac:(vm_compute;repeat constructor;discriminate)).
 - split.
   + refine (eq_trans _ (reset_mux _ _ 276707 119 268 3 173321 _ _ H ltac:(lia) ltac:(vm_compute;reflexivity) B V ltac:(auto))).
     exact (Capture.capture _ _ _ G Y 3 (Tap 268336 3 None 871 1073) (Tap 276707 3 None 119 268) ltac:(vm_compute;repeat constructor;discriminate)).

   + refine (eq_trans _ (reset_mux _ _ 276706 133 555 3 173319 _ _ H ltac:(lia) ltac:(vm_compute;reflexivity) B W ltac:(auto))).
     exact (Capture.capture _ _ _ G Y 3 (Tap 268337 3 None 871 1074) (Tap 276706 3 None 133 555) ltac:(vm_compute;repeat constructor;discriminate)).
Qed.
End FrontCountEdge.
