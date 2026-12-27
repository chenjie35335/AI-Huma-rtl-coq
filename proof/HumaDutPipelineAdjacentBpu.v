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
Module PipelineAdjacentBpu.
Import MatchTree.
Lemma sampled init env s j tr k p n a u v :
 DutTrace.legal init env s (S j) -> MatchDecodeBus.powered (env j)=true ->
 well tr -> width_of_tree tr=301 -> 
 row_at cells u v=Some (assignment a 301 (VExprCond (node 2) (MatchTree.expr tr) (RV.lit 301 0))) ->
 Capture.ff 32 (Tap k 32 None p n) (Tap a 301 (Some 227) u v) ->
 word (cycle s (S j)) k=MatchExtract.cut (contents (cycle s j) tr) 227 32.
Proof.
 intros L Y T W R F.
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H A]]. rewrite Y in A.
 destruct (DutEdge.at_edge _ _ _ _ L) as [e [J U]].
 pose proof (MatchTree.evaluate _ _ _ H T) as V. rewrite W in V.
 pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ true _ 0 R ltac:(lia) A V ltac:(split;[lia|reflexivity])) as G.
 pose proof (Capture.capture _ _ _ J U _ _ _ F) as Q.
 change (word (fst(s (S j))) k=StqWrite.cut (word (fst(s j)) a) 227 32) in Q.
 rewrite (MatchFtqBus.same _ _ _ _ _ G) in Q.
 exact Q.
Qed.
Definition yes:=
 Cat (Cat (Field 1 (Tap 161605 1 None 122 493)) (Field 8 (Tap 328632 8 None 196 87)))
     (Cat (Field 32 (Tap 328633 32 None 217 205)) (Field 37 (Tap 328634 37 None 277 189))).
Definition no:=
 Cat (Field 1 (Tap 262154 1 None 867 344))
     (Cat (Cat (Cat (Field 1 (Tap 262160 1 None 867 350)) (Field 3 (Tap 262159 3 None 867 349)))
          (Cat (Field 3 (Tap 262161 3 None 867 351)) (Field 1 (Tap 262158 1 None 867 348))))
     (Cat (Cat (Field 32 (Tap 262155 32 None 867 345)) (Field 3 (Tap 262153 3 None 867 343)))
          (Cat (Field 2 (Tap 262156 2 None 867 346)) (Field 32 (Tap 262157 32 None 867 347))))).
Lemma left:well yes.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma right:well no.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma select d st: observed d st ->
 MatchExtract.cut (word st 277668) 37 32 =
 (if LoadLogic.flag st 168237 then word st 328633 else word st 262155).
Proof.
 intro H.
 pose proof (LoadLogic.mux d st H 277668 355 590 78 168237 (expr yes) (expr no) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia)
   (LoadLogic.tap_bit d st H 168237 352 463 ltac:(vm_compute;auto))
   (MatchTree.evaluate _ _ _ H left) (MatchTree.evaluate _ _ _ H right)) as V.
 rewrite (MatchFtqBus.same _ _ _ _ _ V). destruct (LoadLogic.flag st 168237).
 - exact (MatchExtract.full _ _ _ 37 32 328633 H left ltac:(lia) ltac:(lia)
     ltac:(change (37+32<=78);lia) eq_refl (proj1 (PhysicalPc.get _ _ H 328633 32 217 205 ltac:(vm_compute;auto)))).
 - exact (MatchExtract.full _ _ _ 37 32 262155 H right ltac:(lia) ltac:(lia)
     ltac:(change (37+32<=78);lia) eq_refl (proj1 (PhysicalPc.get _ _ H 262155 32 867 345 ltac:(vm_compute;auto)))).
Qed.
Theorem capture init env s j : DutTrace.legal init env s (S j) -> MatchDecodeBus.powered (env j)=true ->
 let st:=cycle s j in let next:=cycle s (S j) in
 word next 262155=word st 328722 /\
 word next 262254=(if LoadLogic.flag st 168237 then word st 328633 else word st 262155).
Proof.
 intros L Y st next. unfold next.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 assert (A:well PtabPipeline.payload0) by (vm_compute;repeat constructor;discriminate).
 assert (B:well PtabPipeline.payload1) by (vm_compute;repeat constructor;discriminate).
 split.
 - rewrite (sampled _ _ _ _ PtabPipeline.payload0 262155 867 345 277633 527 91 L Y A
   eq_refl ltac:(vm_compute;reflexivity) ltac:(vm_compute;repeat constructor;discriminate)).
   exact (MatchExtract.full _ _ _ 227 32 328722 H A ltac:(lia) ltac:(lia)
    ltac:(change (227+32<=301);lia) eq_refl (proj1 (PhysicalPc.get _ _ H 328722 32 503 650 ltac:(vm_compute;auto)))).
 - rewrite (sampled _ _ _ _ PtabPipeline.payload1 262254 867 444 277632 356 421 L Y B
   eq_refl ltac:(vm_compute;reflexivity) ltac:(vm_compute;repeat constructor;discriminate)).
   rewrite (MatchExtract.extract _ _ 227 32 277668 37 B ltac:(lia) ltac:(lia)
      ltac:(change (227+32<=301);lia) eq_refl).
   exact (select _ _ H).
Qed.
End PipelineAdjacentBpu.
