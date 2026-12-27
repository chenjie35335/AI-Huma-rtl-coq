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
From Huma Require Import HumaDutPipelineExtend HumaDutPipelineFtq HumaDutContNextGate
 HumaDutMatchDiagJoint HumaDutMatchDiag HumaDutMatchDiagField HumaDutMatchDiagAll
 HumaDutMatchDiagTrace HumaDutMatchDiagVa HumaDutStqFastTypeQNoA HumaDutMatchSource HumaDutSlots.
Module PipelineLanes.
Import MatchDiagJoint.
Theorem ports init env s j:DutTrace.legal init env s j ->
 StqFastTypeQNoA.rv32im s j -> forall i,(i<8)%nat ->
 forall n,(n<3)%nat -> DutTrace.guarded (fst(s j)) (MatchDiag.report i n).
Proof.
 intros L N i I n T.
 apply (proj2 (reduction _ _ _ _ i n L I ltac:(lia))). intros [R V].
 destruct (ContGate.context _ _ _ _ L) as (d&_&_&Z).
 assert (B:ContGate.rst (fst(s j))=true).
 { destruct (ContGate.rst (fst(s j))) eqn:X;[reflexivity|].
   destruct R as [_ R],Z as [_ Z]. rewrite R in Z. discriminate. }
 destruct (PipelineExtend.extend _ _ _ _ _ L N I B V) as (e&u&P&M&E&A&D).
 pose proof (PipelineFtq.selected_ports _ _ _ _ P M) as F.
 cbv zeta in F. rewrite A in F. specialize (F E n T).
 change (DutTrace.guarded (fst(u j)) (MatchDiag.report i n)) in F.
 rewrite (proj1 (D j (le_n j))) in F.
 exact (proj1 (reduction _ _ _ _ i n L I ltac:(lia)) F (conj R V)).
Qed.
Definition faults env s j:=forall i,(i<8)%nat ->
 active env j (fst(s j)) i ->
 MatchDiagTrace.view (MatchSource.group env s j i) MatchDiagField.Fault=MatchDiagVa.rob_fault (fst(s j)) i.
Theorem reduce init env s j:DutTrace.legal init env s j ->
 StqFastTypeQNoA.rv32im s j -> (MatchSource.diagnostics env s j <-> faults env s j).
Proof.
 intros L N. split.
 - intros D i I A. exact (proj2 (proj2 (proj2 (D i I A)))).
 - intro D. apply (proj1 (MatchSource.reduce_diagnostics _ _ _ _ L)).
   apply (proj2 (MatchDiagAll.reduction_all _ _ _ _ L)).
   intros i I. apply (proj1 (MatchDiagAll.slot _ _ _ _ _ L I)).
   intros n T. destruct (Nat.eq_dec n 3) as [->|B];[|apply (ports _ _ _ _ L N i I);lia].
   apply (proj2 (reduction _ _ _ _ i 3 L I ltac:(lia))). intro A.
   cbn [checks]. unfold selected. rewrite (MatchSource.recorded _ _ _ _ _ L). exact (D i I A).
Qed.
End PipelineLanes.
