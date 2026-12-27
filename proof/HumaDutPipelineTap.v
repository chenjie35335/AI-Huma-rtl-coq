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
From Huma Require Import HumaDutIqCount HumaDutIqCountEdge HumaDutMatchDecodeBus.
From Huma Require Import HumaDutReadRoute.
From Huma Require Import HumaDutFrontCount HumaDutFrontCountEdge HumaDutMatchPipeEdge.
From Huma Require Import HumaDutMatchTree HumaDutMatchExtract HumaDutStqWrite.
Module PipelineTap.
Import MatchTree.
(* A reset mux drives an aggregate. A mapped flip-flop captures a single bit. *)
Lemma sampled init env s j tr w off k p n a u v b x y :
 DutTrace.legal init env s (S j) -> well tr -> width_of_tree tr=w ->
 0<=off -> off+1<=w -> MatchExtract.seek tr off 1=Some (b,0) -> located x y b 1 ->
 row_at cells u v=Some (assignment a w (VExprCond (node 2) (expr tr) (RV.lit w 0))) ->
 Capture.ff 1 (Tap k 1 None p n) (Tap a w (Some off) u v) ->
 flag (fst(s (S j))) k=(MatchDecodeBus.powered (env j) && flag (fst(s j)) b).
Proof.
 intros L T W O B S0 Loc R F.
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H A]].
 destruct (DutEdge.at_edge _ _ _ _ L) as [e [J U]].
 pose proof (evaluate _ _ _ H T) as V. rewrite W in V.
 assert (Z0:good d (fst(s j)) w (RV.lit w 0) 0) by
   (split;[split;[lia|apply Z.pow_pos_nonneg;lia]|reflexivity]).
 pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ R ltac:(lia) A V Z0) as G.
 pose proof (Capture.capture _ _ _ J U _ _ _ F) as Q.
 change (word (fst(s (S j))) k=StqWrite.cut (word (fst(s j)) a) off 1) in Q.
 rewrite (same _ _ _ _ _ G) in Q.
 pose proof (MatchExtract.full _ _ _ off 1 b H T O ltac:(lia) ltac:(lia) S0
  (proj1 (PhysicalPc.get _ _ H b 1 x y Loc))) as D.
 unfold MatchExtract.cut in D. unfold flag. rewrite Q.
 destruct (MatchDecodeBus.powered (env j));[now rewrite D|].
 unfold StqWrite.cut. rewrite bitSlice_alt by lia. unfold bitSlice'.
 rewrite Z.div_0_l,Z.mod_0_l by (apply Z.pow_nonzero;lia). reflexivity.
Qed.
End PipelineTap.
