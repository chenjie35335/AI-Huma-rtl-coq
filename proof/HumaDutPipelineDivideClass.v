From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutExAluEnable.
From Huma Require Import HumaDutExAluDispatch0 HumaDutExAluDispatch0 HumaDutExAluDispatch2
 HumaDutExAluDispatch2 HumaDutStqFastTypeQBHeldClass HumaDutStqFastTypeQBHeldDecode.
From Huma Require Import HumaDutStqFastTypeQBHeldFeedback HumaDutStqFastTypeQBHeldSelectAlu HumaDutCsrNormalSlotMux HumaDutCsrNormalIssue.
From Huma Require Import HumaDutExAluDispatch4 HumaDutExAluDispatch5 HumaDutNpcDeepLdIqSplit HumaDutStqWrite HumaDutGprIqLayout HumaDutNpcDeepLdIqTicket HumaDutNpcDeepLdIqLong HumaDutStqFastTypeQBHeldSlow.
From Huma Require Import HumaDutPipelineProductClass HumaDutPipelineProductTrace HumaDutMatchExtract.
Module PipelineDivideClass.
Import PipelineProductClass.
Definition encoding x:=x mod 128=51 /\ bitSlice x 25 32=1 /\ 4<=bitSlice x 12 15<8.
Lemma code x : encoding x -> PipelineProductTrace.code_of x=15.
Proof.
 intros [_ [_ E]].
 pose proof (MatchExtract.nested x 12 3 2 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as H.
 change (StqWrite.cut (bitSlice x 12 15) 2 1=bitSlice x 14 15) in H.
 unfold PipelineProductTrace.code_of,PipelineProductTrace.mode. rewrite <-H. remember (bitSlice x 12 15) as f. assert (f=4 \/ f=5 \/ f=6 \/ f=7) as [->|[->|[->| ->]]] by lia;reflexivity.
Qed.
Theorem divide (s:nat->IFF) p n u q d : observed d (fst(s q)) -> (u<6)%nat ->
 StqWrite.cut (word (fst(s q)) (GprIqLayout.arg u)) 0 5=15 ->
 NpcDeepLdIqTicket.circuit s p n u q ->
 (u=1%nat \/ u=3%nat) /\ StqFastTypeQBHeldSlow.slow (fst(s p)) u /\ NpcDeepLdIqLong.chrono s p u q.
Proof.
 intros H U X [[_ (_&_&_&F&_)]|[[S C]|[-> [_ [L _]]]]].
 - contradiction (fast _ _ H _ true U F X).
 - split;[|exact (conj S C)]. pose proof (proj1 C) as F. destruct u as [|[|[|[|u]]]];[|now left| |now right|contradiction].
   + exfalso. exact (distinct _ _ H ExAluDispatch0.port (ReadZero.L 52740 402 350) (ReadZero.L 52741 509 439) 16384 15 ExAluDispatch0.connection
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) F ltac:(lia) X eq_refl).
   + exfalso. exact (distinct _ _ H ExAluDispatch2.port (ReadZero.L 52827 442 289) (ReadZero.L 52828 509 1070) 16384 15 ExAluDispatch2.connection
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) F ltac:(lia) X eq_refl).
 - rewrite (CsrNormalIssue.accepted _ _ H) in L. unfold CsrNormalIssue.handshake in L. rewrite andb_true_iff,Z.eqb_eq in L.
   destruct L as [_ L]. change (StqWrite.cut (word (fst(s q)) (GprIqLayout.arg O)) 0 5=6) in L. congruence.
Qed.
End PipelineDivideClass.
