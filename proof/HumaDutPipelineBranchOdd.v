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
From Huma Require Import HumaDutPipelineAccess HumaDutPipelineClosure HumaDutPipelineBranchLow
 HumaDutPipelineMajorRetired HumaDutPipelineFetchDirect HumaDutPipelineIrqAdmits HumaDutPipelineStable
 HumaDutPipelineTrapEvent.
Module PipelineBranchOdd.
Import PipelineBranchBefore PipelineBranchChoice.
Section Trace.
Variables (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let p:=Capture.prior old i HumaDutSlotsBank0.pc HumaDutCapture0.pc_in.
Let c:=bitSlice (word old 235483) 2 3.
Definition base32:= c=0 /\ p mod 2=0.
Definition misdirected:=p mod 2<>0 /\
 if 103=?LoadHistory.key x then c=0 /\ 2<=(operand env s j false+NpcNextImm.immediate x) mod 4
 else jumps env s j=true.
Lemma residual:(~base32 -> PipelineBranchLow.aligned env s j) <-> ~misdirected.
Proof.
 unfold base32,misdirected,PipelineBranchLow.aligned,PipelineBranchLow.compressed. fold old i x p c.
 destruct (103=?LoadHistory.key x) eqn:J.
 - lia.
 - pose proof (PipelineBranchLow.relative _ J) as F.
   assert (A:(NpcNextImm.immediate x+p) mod 4=0 -> p mod 2=0).
   { intros B. assert (Y:(NpcNextImm.immediate x+p) mod 2=0).
     { rewrite (Znumtheory.Zmod_div_mod 2 4 (NpcNextImm.immediate x+p)) by (try lia;exists 2;reflexivity).
       rewrite B. reflexivity. }
     rewrite Z.add_mod,F,Z.add_0_l,Z.mod_mod in Y by lia. exact Y. }
   destruct (jumps env s j);[|intuition discriminate].
   destruct (Z.eqb_spec c 0);intuition lia.
Qed.
Definition gap:=LdEnable.trap old=false /\ PipelineBranch.supported x /\ misdirected.
Definition tail:=if LdEnable.trap old then True else PipelineFetchDirect.fetch env s j /\ PipelineMajorRetired.data env s j.
Theorem exact:PipelineMajorRetired.tail env s j base32 <-> ~gap /\ tail.
Proof.
 unfold PipelineMajorRetired.tail,tail,gap. fold old i x.
 destruct (LdEnable.trap old);[intuition discriminate|].
 rewrite residual. tauto.
Qed.
End Trace.
Section Failure.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s (S j).
Lemma denied (G:gap env s j):~CsrIrq.arbitration old st.
Proof.
 intros A. destruct G as (T&D&Bad).
 assert (M:~PipelineIrqAdmits.missed old) by exact
   (proj1 (PipelineIrqAdmits.exact _) (proj1 (IrqExact.presence_iff _ _ _ _ _ L E) (proj1 A))).
 exact (proj1 (residual _ _ _) (fun _=>proj2 (proj1 (PipelineAccess.branch _ _ _ _ L E N T M D) A)) Bad).
Qed.
Lemma unchecked (G:gap env s j):~PhysicalChecker.checked st.
Proof.
 intro C. exact (denied G (proj1 (PipelineTrapEvent.arbitration _ _ _ _ L E)
    (conj (PipelineStable.checker_port st 25%nat C ltac:(lia))
          (PipelineStable.checker_port st 26%nat C ltac:(lia))))).
Qed.
End Failure.
End PipelineBranchOdd.
