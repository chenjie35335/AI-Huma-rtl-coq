From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Coq Require Import ZArith Lia Bool.
From Huma Require Import HumaDutTrace HumaDutPipelineDualDecide HumaDutPipelineWakeFind HumaDutPipelineEpochScan HumaDutPipelinePulseCheck HumaDutLdOwnerRead.
Local Open Scope Z_scope.
Module PipelinePulseOrigin.
Definition conflict (s:nat->IFF) p z n:=
 let u:=PipelineWakeFind.stamp p z in
 (17<=u)%nat /\ PipelineDualDecide.conflict (fst(s u)) n.
Lemma found s p z r q: PipelineWakeFind.stamp p z=S(S r) -> (17<=S(S r))%nat ->
 0<=q<64 -> PipelineEpochScan.bad s r q=true ->
 conflict s p z (Z.to_nat (LdOwnerRead.index (fst(s(S(S r)))) q)).
Proof.
 intros X T Q B. unfold conflict. rewrite X. split;[exact T|].
 unfold PipelineEpochScan.bad in B;cbv zeta in B.
 rewrite !andb_true_iff,Z.eqb_eq,PipelinePulseCheck.conflict_spec in B.
 destruct B as [[A C] D]. exists q. refine (conj Q (conj A (conj _ (conj C D)))).
 rewrite Z2Nat.id;[reflexivity|unfold LdOwnerRead.index;apply Z.mod_pos_bound;lia].
Qed.
End PipelinePulseOrigin.
