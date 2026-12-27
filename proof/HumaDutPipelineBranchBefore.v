From Coq Require Import ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaDutTrace HumaDutFrame HumaDutBus HumaDutLoadCore HumaDutSlots
 HumaDutPriority HumaDutEdge HumaDutFrontRetired HumaDutFrontTranslation HumaDutCsrPathExact
 HumaDutStqFastTypeQNoA HumaDutPipelineBranch HumaDutMatchReplay HumaDutNpcDeepRecord
 HumaDutNpcDeepRelay HumaDutSeqCompare HumaDutChecker HumaDutCsrEvent.
From coqutil.Z Require Import BitOps.
Import Frame Bus LoadLogic.
Local Open Scope Z_scope.
From HumaDut Require Import HumaCircuit HumaRTLIL.

#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
From Huma Require Import HumaDutOrdinaryEntry.

From Huma Require Import HumaDutAddMove HumaDutPipelineFlow HumaDutPipelineWidth
 HumaDutPipelineBranchOwner HumaDutPipelineBranchSample HumaDutPipelineBranchPorts
 HumaDutPipelineSourceValue HumaDutPipelineOperandReference HumaDutPipelineRegisterReference
 HumaDutStqFastTypeRetire HumaDutGprPositive HumaDutStqDataVersion HumaDutLoadDecode HumaDutNpcFetch
 HumaDutEdgeRetire.
From Huma Require Import HumaDutPipelineWakeSource HumaDutWbRobNonzero HumaDutRobDonePhysical HumaDutNpcDeepIqHistory.
From Huma Require Import HumaDutNpcDeepLdIqNetworks HumaDutNpcDeepDecision HumaDutPipelineSymmetry.
From Huma Require Import HumaDutPipelineFetchReport HumaDutIrqExact HumaDutIrqWinner HumaDutCsrIrq
 HumaDutLdStep HumaDutLdEnable HumaDutNpcNextImm HumaDutNpcDeepRob HumaDutNpcDeepRaw
 HumaDutNpcDeepVector HumaDutPipelineZicsrPermit HumaDutFaultFetch HumaDutGprOrigin HumaDutGprOriginMatch.
From Huma Require Import HumaDutPipelineBranchChoice HumaDutPipelineBranchInputs
 HumaDutPipelineBranchAlign HumaDutPipelineBranchFault HumaDutPipelineReturnNext
 HumaDutPipelineBranchTarget HumaDutSeqTotal HumaDutNpcNextStep HumaDutNpcNextMux
 HumaDutLoadHistory HumaDutCapture HumaDutCapture0 HumaDutSlotsBank0 HumaDutFetchLine HumaDutSequential HumaDutNpc.
Module PipelineBranchBefore.
Import PipelineBranchChoice PipelineBranchAlign.
Lemma quantum old a x p:
 (if 103=?LoadHistory.key x then indirect (word old 235483) a (NpcNextImm.immediate x)
  else direct (word old 235483) p (NpcNextImm.immediate x))=true <->
 dest a x p mod PipelineReturnNext.quantum old=0.
Proof.
 unfold dest,indirect,direct,PipelineReturnNext.quantum,NpcNextMux.even.
 pose proof (bitSlice_bounds 2 3 (word old 235483)) as H.
 change (0<=bitSlice (word old 235483) 2 3<2) in H.
 destruct (103=?LoadHistory.key x).
 - set (v:=(a+_) mod 2^32).
   destruct (Z.eq_dec (bitSlice (word old 235483) 2 3) 0) as [Z|Z].
   + rewrite Z. change ((bitSlice v 1 2=?0)=true <-> v/2*2 mod 4=0).
     rewrite Z.eqb_eq,bitSlice_alt by lia. unfold bitSlice'.
     change (v/2 mod 2=0 <-> v/2*2 mod 4=0). replace 4 with (2*2) by reflexivity. rewrite Z.mul_mod_distr_r by lia. lia.
   + assert (U:bitSlice (word old 235483) 2 3=1) by lia. rewrite U.
     change (true=true <-> v/2*2 mod 2=0). split;[intro;apply Z.mod_mul;lia|reflexivity].
 - destruct (Z.eq_dec (bitSlice (word old 235483) 2 3) 0) as [Z|Z].
   + rewrite Z. cbn [Z.eqb]. rewrite Z.eqb_eq,bitSlice_alt by lia.
     unfold bitSlice'. rewrite Z.pow_0_r,Z.div_1_r. reflexivity.
   + assert (U:bitSlice (word old 235483) 2 3=1) by lia. rewrite U. replace (1=?1) with true by reflexivity;replace (1=?0) with false by reflexivity.
     rewrite Z.eqb_eq,bitSlice_alt by lia. unfold bitSlice'. rewrite Z.pow_0_r,Z.div_1_r. reflexivity.
Qed.
Lemma clear_test x y:x && negb y=false <-> (x=true -> y=true).
Proof. destruct x,y;cbn;intuition discriminate. Qed.
Section Retire.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let p:=Capture.prior old i HumaDutSlotsBank0.pc HumaDutCapture0.pc_in.
Definition operand b:=StqDataVersion.fetch s (PipelineRegisterReference.version old j i x b).
Definition jumps:=taken (operand false) (operand true) x.
Definition destination:=dest (operand false) x p.
Definition aligned:=jumps=true -> destination mod PipelineReturnNext.quantum old=0.
Definition target:=Npc.target old i=(if jumps then destination else (p+4) mod 2^32).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis T:LdEnable.trap old=false.
Hypothesis I:IrqWinner.admits old.
Hypothesis B:PipelineBranch.supported x.
Hypothesis F:PipelineFetchReport.accepts old i=true.
Let R:=PipelineBranchInputs.operands _ _ _ _ L E N T I B F.
Theorem fault:word st 215646=0 <-> aligned.
Proof.
 destruct R as [Ac [U [Imm [A D]]]]. fold old st i x in Ac,U,Imm,A,D.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as Act.
 assert (IRQ:word st 208728=0).
 { apply (LdStep.zero d st H 208728 160 14 ltac:(vm_compute;auto)).
   rewrite (LdStep.irq d st H Act).
   exact (eq_trans (eq_sym (proj2 (IrqExact.presence_iff _ _ _ _ i L E) I)) (proj1 (proj1 (orb_false_iff _ _) T))). }
 destruct (PipelineBranchAlign.trace _ _ _ _ L) as [C J]. fold old st i p in C,J.
 pose proof (PipelineBranchFault.exact _ _ H Act IRQ Ac) as EQ. fold st in EQ. rewrite EQ,U,PipelineBranchChoice.selected,
    (operands _ _ _ _ _ A D),C,J,Imm.
 fold (operand false) (operand true) jumps. unfold aligned,destination.
 rewrite <-quantum. destruct (103=?LoadHistory.key x) eqn:K.
 - apply Z.eqb_eq in K. pose proof (PipelineBranchChoice.low x) as Y. rewrite <-K in Y.
   change (103=x mod 128) in Y. assert (W:x mod 128<>111) by lia. rewrite (A W).
   fold (operand false). apply clear_test.
 - apply clear_test.
Qed.
Theorem next:PipelineBranchTarget.target old st i <-> target.
Proof.
 destruct R as [_ [_ [Imm [A D]]]]. fold old st i x in Imm,A,D.
 assert (X:FetchLine.instruction old i=x).
 { unfold old. rewrite (Sequential.instruction _ _ _ _ i (DutEdge.previous _ _ _ _ L) (proj1 (Slots.on_trace _ _ _ _ L))).
   exact (eq_sym (proj2 (PipelineWidth.instruction _ _ _ _ L N E))). }
 unfold PipelineBranchTarget.target,NpcNextStep.successor,SeqTotal.taken. rewrite X.
 rewrite (PipelineBranchChoice.next _ _ _ _ _ B Imm A D). reflexivity.
Qed.
End Retire.
End PipelineBranchBefore.
