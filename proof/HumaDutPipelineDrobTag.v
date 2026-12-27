From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots.
Import Frame Bus.
From Huma Require Import HumaDutPriority HumaDutEdge.
From Huma Require Import HumaDutPipelineDrobAge HumaDutPipelineDrobPf HumaDutPipelineDrobEdge
 HumaDutPipelineDrobRead HumaDutPipelineTrapStepPulse HumaDutPipelineTrapStepRecords
 HumaDutStqFastTypeQNoA HumaDutPtwNextDrob HumaDutPtwNextDrobRead HumaDutCsrIrq.
Module PipelineDrobTag.
Theorem same init env s j:
 DutTrace.legal init env s (S j) ->
 Priority.event (env j) (env(S j)) (fst(s j)) (Slots.slot (env(S j))) ->
 StqFastTypeQNoA.rv32im s j ->
 CsrIrq.synchronous (fst(s j))=true -> PipelineTrapStepRecords.page s j ->
 PtwDrobRead.same (fst(s j)) (Slots.slot (env(S j)))=true.
Proof.
 intros L E N Y Pg.
 destruct (PipelineDrobPf.written _ _ _ _ L E N Y Pg) as (t&m&k&c&Orig&Choice).
 pose proof (PipelineDrobAge.agree _ _ _ _ L E N Y Pg t m k c Orig Choice) as F.
 destruct Choice as [K [C Last]]. pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (PipelineDrobEdge.held _ _ _ _ _ _ _ P
    (proj1 (PtwDrob.on_trace _ _ _ _ _ P (proj1 (Slots.on_trace _ _ _ _ L)))) Last) as D.
 pose proof (eq_trans D F) as R.
 rewrite (PipelineTrapStepPulse.first _ _ _ _ L E Y) in R |- *.
 exact (PipelineDrobRead.same _ _ _ _ P R).
Qed.
End PipelineDrobTag.
