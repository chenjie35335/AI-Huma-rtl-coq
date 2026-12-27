From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From Huma Require Import HumaDutBus HumaDutPriority HumaDutGprOrigin HumaDutLdEnable
 HumaDutStqFastTypeQNoA HumaDutRobDonePhysical.
From coqutil.Z Require Import BitOps.
Import Bus.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutWbRob HumaDutWbRobNonzero HumaDutWbRobPacket HumaDutReadZero.
From Huma Require Import HumaDutPipelineProductRead HumaDutWbRobOwned HumaDutGprOriginMatch
 HumaDutPipelineDivideClass HumaDutPipelineDivideDrive HumaDutArbExec HumaDutPipelineProductStall HumaDutExDiv.
Module PipelineDivideStall.
Import WbRob WbRobNonzero ReadZero PipelineProductStall.
Lemma produced init env s k i t m p :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env (S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k ->
 LdEnable.trap (fst(s k))=false ->
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 PipelineDivideClass.encoding x -> bitSlice x 7 12<>0 ->
 let n:=RobPhysical.index (fst(s k)) i in
 allocated_lane s k n t m -> (S(S t)<=p<k)%nat ->
 PipelineProductRead.operands prior s k p n t m ->
 forall w l r,In (w,(l,r)) mapping -> enabled (fst(s p)) w=true -> rob_idx (fst(s p)) w=Z.of_nat n ->
 WbRobPacket.allowed (fst(s p)) w=true /\ WbRobPacket.writes (fst(s p)) w=true /\
 regtag (fst(s p)) w=WbRobOwned.rename s t m /\
 word (fst(s p)) (id (ArbExec.result r))=ExDiv.DC.expected (PipelineDivideDrive.model (bitSlice x 12 15) (word (fst(s(S k))) 215200) (word (fst(s(S k))) 215215)).
Proof. exact (PipelineProductStall.route init env s k i t m p Divide). Qed.
End PipelineDivideStall.
