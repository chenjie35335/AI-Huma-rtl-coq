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
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWalkNextIqArray.
Import MatchFtqBus WalkIq.
From Huma Require Import HumaDutWalkNextIqMask HumaDutStqPack.
From Huma Require Import HumaDutWalkNextIqRead HumaDutArbBus HumaDutLoadCore HumaDutStqWrite HumaDutWalkNextIqFlat.
Import ArbBus LoadLogic.
From Huma Require Import HumaDutWbRobMask HumaDutPclenFifoData HumaDutPtabCount HumaDutPtabFlow HumaDutMatchFront HumaDutStq.
From Huma Require Import HumaDutPtabPipeline HumaDutPtabIssue HumaDutPtabCredit HumaDutMatchPipeEdge
 HumaDutMatchTree HumaDutMatchExtract HumaDutMatchDecodeBus HumaDutReadRoute HumaDutCsrIrq HumaDutWbRobRetained.
Import MatchFront.
Module NpcDeepJalFaPipe.
Import MatchTree.
Lemma sampled init env s j tr k p n a u v b x y :
 DutTrace.legal init env s (S j) -> MatchDecodeBus.powered (env j)=true ->
 well tr -> width_of_tree tr=301 -> MatchExtract.seek tr 268 32=Some (b,0) -> located x y b 32 ->
 row_at cells u v=Some (assignment a 301 (VExprCond (node 2) (MatchTree.expr tr) (RV.lit 301 0))) ->
 Capture.ff 32 (Tap k 32 None p n) (Tap a 301 (Some 268) u v) ->
 word (cycle s (S j)) k=word (cycle s j) b.
Proof.
 intros L Y T W S0 Loc R F.
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H A]]. rewrite Y in A.
 destruct (DutEdge.at_edge _ _ _ _ L) as [e [J U]].
 pose proof (MatchTree.evaluate _ _ _ H T) as V. rewrite W in V.
 pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ true _ 0 R ltac:(lia) A V ltac:(split;[lia|reflexivity])) as G.
 pose proof (Capture.capture _ _ _ J U _ _ _ F) as Q.
 change (word (fst(s (S j))) k=StqWrite.cut (word (fst(s j)) a) 268 32) in Q.
 rewrite (MatchFtqBus.same _ _ _ _ _ G) in Q.
 exact (eq_trans Q (MatchExtract.full _ _ _ 268 32 b H T ltac:(lia) ltac:(lia) ltac:(lia) S0
  (proj1 (PhysicalPc.get _ _ H b 32 x y Loc)))).
Qed.
Lemma capture init env s j : DutTrace.legal init env s (S j) -> MatchDecodeBus.powered (env j)=true ->
 word (cycle s (S j)) 262135=word (cycle s j) 168277 /\
 word (cycle s (S j)) 262235=word (cycle s j) 262135.
Proof.
 intros L Y. split.
 - refine (sampled _ _ _ _ PtabPipeline.payload0 262135 867 325 277633 527 91 168277 57 328 L Y
  _ eq_refl eq_refl _ _ _);vm_compute;repeat constructor;discriminate.
 - refine (sampled _ _ _ _ PtabPipeline.payload1 262235 867 425 277632 356 421 262135 867 325 L Y
  _ eq_refl eq_refl _ _ _);vm_compute;repeat constructor;discriminate.
Qed.
End NpcDeepJalFaPipe.
