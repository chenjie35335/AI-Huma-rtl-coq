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
From Huma Require Import HumaDutPipelineBranchBefore HumaDutNpcNextDirect HumaDutNpcNextField HumaDutMemAlign.
Module PipelineBranchLow.
Import PipelineBranchBefore PipelineBranchChoice.
Lemma relative x:(103=?LoadHistory.key x)=false -> NpcNextImm.immediate x mod 2=0.
Proof.
 intro J. unfold NpcNextImm.immediate,NpcNextField.jalr. rewrite J.
 destruct (NpcNextField.br x);unfold NpcNextDirect.offset_b,NpcNextDirect.offset_j;cbv zeta;
 replace 2 with (2^1) by reflexivity;repeat rewrite MemAlign.lower by lia;reflexivity.
Qed.
Lemma low2 v:(v mod 2^32) mod 2=v mod 2.
Proof. symmetry. apply Znumtheory.Zmod_div_mod;try lia. exists 2147483648;reflexivity. Qed.
Lemma low4 v:(v mod 2^32) mod 4=v mod 4.
Proof. symmetry. apply Znumtheory.Zmod_div_mod;try lia. exists 1073741824;reflexivity. Qed.
Lemma indirect v:NpcNextMux.even (v mod 2^32) mod 4=0 <-> v mod 4<2.
Proof.
 unfold NpcNextMux.even. rewrite <-(low4 v).
 set (q:=v mod 2^32). pose proof (Z.div_mod q 2 ltac:(lia)).
 pose proof (Z.mod_pos_bound q 2 ltac:(lia)).
 pose proof (Z.div_mod q 4 ltac:(lia)). pose proof (Z.mod_pos_bound q 4 ltac:(lia)).
 pose proof (Z.div_mod (q/2*2) 4 ltac:(lia)). pose proof (Z.mod_pos_bound (q/2*2) 4 ltac:(lia)). lia.
Qed.
Section Step.
Variables (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let p:=Capture.prior old i HumaDutSlotsBank0.pc HumaDutCapture0.pc_in.
Definition compressed:=bitSlice (word old 235483) 2 3<>0.
Definition aligned:=
 if 103=?LoadHistory.key x then compressed \/
   (operand env s j false + NpcNextImm.immediate x) mod 4<2
 else jumps env s j=true ->
   if bitSlice (word old 235483) 2 3=?0 then (NpcNextImm.immediate x+p) mod 4=0 else p mod 2=0.
Lemma exact:PipelineBranchBefore.aligned env s j <-> aligned.
Proof.
 unfold PipelineBranchBefore.aligned,aligned,destination,dest,PipelineReturnNext.quantum,compressed.
 fold old i x p. destruct (103=?LoadHistory.key x) eqn:J.
 - assert (Jump:jumps env s j=true).
   { unfold jumps,taken,PipelineBranchFault.decision. fold i x. apply Z.eqb_eq in J. rewrite <-J. reflexivity. }
   destruct (Z.eqb_spec (bitSlice (word old 235483) 2 3) 0) as [C|C].
   + rewrite indirect. tauto.
   + unfold NpcNextMux.even. rewrite Z.mod_mul by lia. tauto.
 - destruct (bitSlice (word old 235483) 2 3=?0).
   + rewrite low4. reflexivity.
   + rewrite low2,Z.add_mod, (relative _ J), Z.add_0_l,Z.mod_mod by lia. reflexivity.
Qed.
End Step.
End PipelineBranchLow.
