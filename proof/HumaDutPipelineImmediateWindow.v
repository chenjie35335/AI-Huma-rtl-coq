From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From Huma Require Import HumaDutBus HumaDutPriority HumaDutGprOrigin HumaDutStqFastTypeQNoA
 HumaDutRobDonePhysical.
From coqutil.Z Require Import BitOps.
Import Bus.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutWbRob HumaDutWbRobNonzero.
From Huma Require Import HumaDutStqFastTypeQBHeldRelay HumaDutStqFastTypeQBHeldSelectAlu
 HumaDutGprIqLayout.
From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutGprIqGrant HumaDutGprOrigin HumaDutBus.

From Huma Require Import HumaDutRobDonePhysical.
From Huma Require Import HumaDutWbRobTransition HumaDutStqFastTypeQNoA.

From Huma Require Import HumaDutPipelineImmediateTrace HumaDutPipelineImmediateLatch HumaDutPipelineImmediateReplay
 HumaDutPipelineSourceValue HumaDutPipelineOperandGrant HumaDutMoveRoute HumaDutArithmetic HumaDutAddProducer
 HumaDutSlots HumaDutSlotsBank0 HumaDutCapture HumaDutCapture0 HumaDutUpper HumaDutUpperExecution HumaDutArbBus
 HumaDutNpcNextIndirect HumaDutPrf.
Module PipelineImmediateWindow.
Import WbRob WbRobNonzero WbRobTransition StqFastTypeQBHeldSelectAlu.
Definition inputs (s:nat->IFF) k i x :=
 let n:=RobPhysical.index (fst(s k)) i in
 forall t m,allocated_lane s k n t m ->
 forall p,(S(S t)<=p<k)%nat -> clears s p n ->
 forall u,(u<6)%nat -> enabled (fst(s p)) (win u)=true -> rob_idx (fst(s p)) (win u)=Z.of_nat n ->
 forall q, StqFastTypeQBHeldRelay.prior s p n u q ->
 GprIqGrant.route s t m q (GprIqLayout.arg u) ->
 (x mod 128=19 -> PipelineSourceValue.ready s k i q x false) /\
 (x mod 128=23 -> word (fst(s q)) (PipelineImmediateLatch.insn_pc u)=Capture.prior (fst(s k)) i pc pc_in).
Definition source (s:nat->IFF) k i x:=
 if x mod 128=?23 then Capture.prior (fst(s k)) i pc pc_in
 else if x mod 128=?19 then word (fst(s(S k))) 215200 else 0.
Lemma replay init env s k :
 DutTrace.legal init env s (S k) ->
 let i:=Slots.slot (env(S k)) in Priority.event (env k) (env(S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k -> Arithmetic.normal env s k i ->
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 PipelineImmediateTrace.encoding x -> (x mod 128=19 -> MoveRoute.marker s k i<>1) ->
 bitSlice x 7 12<>0 -> Prf.preg (fst(s k)) i<>0 -> inputs s k i x ->
 UpperExecution.data s k i (PipelineImmediateTrace.pc x) (source s k i x) (PipelineImmediateTrace.imm x).
Proof.
 intros L i E N C x O No NZ Tag D.
 refine (PipelineImmediateReplay.from_issue _ _ _ _ _ _ L E N (proj1 C) O No NZ Tag _).
 intros t m A p P Cl u U En Y q Q G.
 destruct (D t m A p P Cl u U En Y q Q G) as [Add Pc].
 unfold source,PipelineImmediateTrace.pc. fold x. destruct (x mod 128=?23) eqn:J;[apply Pc;now apply Z.eqb_eq|].
 pose proof (proj1 Q) as T.
 refine (proj1 (PipelineOperandGrant.issued _ _ _ _ t m q u L E N C A ltac:(lia) U G (proj1 O) _)).
 intro R. refine (PipelineSourceValue.read _ _ _ _ _ t m q x false L E A _ (Add R)).
 destruct G as (g&l&h&[S0 _]&_);lia.
Qed.
Lemma upper s k i x : Upper.upper x ->
 UpperExecution.data s k i (PipelineImmediateTrace.pc x) (source s k i x) (PipelineImmediateTrace.imm x) ->
 UpperExecution.upper s k i x (Capture.prior (fst(s k)) i pc pc_in).
Proof.
 intros O. unfold UpperExecution.upper,PipelineImmediateTrace.pc,source,PipelineImmediateTrace.imm.
 assert (B:0<=Upper.uimm x<2^32).
 { unfold Upper.uimm. pose proof (bitSlice_bounds 12 32 x) as R.
   change (0<=bitSlice x 12 32<1048576) in R. change (0<=bitSlice x 12 32*4096<4294967296). lia. }
 replace (x mod 128=?19) with false by (symmetry;apply Z.eqb_neq;destruct O;lia).
 rewrite (Z.mod_small _ _ B). auto.
Qed.
Lemma add s k i x : AddProducer.encoding x ->
 UpperExecution.data s k i (PipelineImmediateTrace.pc x) (source s k i x) (PipelineImmediateTrace.imm x) ->
 AddProducer.data s k i x.
Proof.
 intros [O F]. unfold AddProducer.data,PipelineImmediateTrace.pc,source,PipelineImmediateTrace.imm.
 rewrite O. change (UpperExecution.data s k i false (word (fst(s(S k))) 215200) (NpcNextIndirect.immediate x mod 2^32) -> AddProducer.data s k i x).
 assert (B:0<=NpcNextIndirect.immediate x<2^32) by exact (ArbBus.range _ _ 20 12 ltac:(lia) ltac:(lia)).
 rewrite (Z.mod_small _ _ B). auto.
Qed.
End PipelineImmediateWindow.
