From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutPipelineClass HumaDutPipelineAdjacent HumaDutPipelineExtend
 HumaDutContNextGate HumaDutNpc HumaDutStqFastTypeQNoA HumaDutPriority HumaDutRobDone HumaDutCsrIrq
 HumaDutLdEnable HumaDutSharedIssue HumaDutFrontRetired HumaDutEdge HumaDutSequential HumaDutNpcDeepVector
 HumaDutSlots HumaDutLoadCore.
Module PipelineAdjacentOpcode.
Theorem ordinary init env s j i :
 DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j -> (i<7)%nat ->
 let st:=fst(s j) in ContGate.rst st=true -> ContGate.active st (S i)=true -> Npc.ctl st i=false ->
 let op:=Sequential.fetch env s j i mod 128 in op<>99 /\ op<>103 /\ op<>111.
Proof.
 intros L N I st R A C op.
 destruct (PipelineAdjacent.prior _ _ _ _ L i I A) as [V Y].
 assert (B:(i<8)%nat) by lia.
 destruct (PipelineExtend.extend _ _ _ _ _ L N B R V) as (e&u&K&M&E&Z&D).
 pose proof (DutEdge.previous _ _ _ _ K) as P.
 pose proof (proj1 (D j (le_n j))) as G.
 assert (E1:Priority.event (e j) (e(S j)) (fst(u j)) (S i)).
 { destruct E as [X [U _]]. rewrite G. exact (conj X (conj U Y)). }
 destruct (RobDone.event _ _ _ _ _ K E1) as (_&_&F&_&_&Q).
 assert (T:LdEnable.trap (fst(u j))=false).
 { unfold LdEnable.trap,CsrIrq.synchronous.
   destruct (CsrIrq.taken _) eqn:U;[discriminate (F eq_refl)|].
   destruct (LoadLogic.flag _ 58453) eqn:W;[destruct (Q eq_refl) as [X _];discriminate X|reflexivity]. }
 pose proof (FrontRetired.history _ _ _ _ P M) as Hist.
 pose proof (FrontRetired.active _ _ _ _ K) as U. cbv zeta in U. rewrite Z in U.
 pose proof (proj1 (FrontRetired.exact_word _ _ _ _ _ P (U E Hist))) as X.
 rewrite <-(Sequential.instruction _ _ _ _ _ P B),G,(Sequential.instruction _ _ _ _ _ L B) in X.
 pose proof (PipelineClass.control _ _ _ _ _ K B E (SharedIssue.consistent _ _ _ _ i P (or_intror Hist)) T) as W.
 cbv zeta in W. rewrite X,G in W. fold st op in W.
 assert (H:~NpcDeepVector.legal op) by (intro H;rewrite (proj2 (W H)) in C;discriminate).
 unfold NpcDeepVector.legal in H. tauto.
Qed.
End PipelineAdjacentOpcode.
