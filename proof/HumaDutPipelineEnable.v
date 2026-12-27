From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutSlots.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutPriority.

From Huma Require Import HumaDutMatchReplay HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutCsrIrq.

From Huma Require Import HumaDutLdEnable.

From Huma Require Import HumaDutCsrIrq.

From Huma Require Import HumaDutStqProtocol HumaDutLoadHistory.

From Huma Require Import HumaDutStoreSingle HumaDutFetchLine HumaDutCsrEvent HumaDutSequential
 HumaDutCsrIrq.
From Huma Require Import HumaDutStqFastTypeQNoA HumaDutFrontRetired HumaDutSharedIssue
 HumaDutGprOrigin HumaDutGprOriginMatch.
From Huma Require Import HumaDutStqProtocol.
From Huma Require Import HumaDutNpcDeepTagUnited HumaDutStqFastTypeAlu HumaDutStqFastTypeNormal
 HumaDutStqFastTypeStore HumaDutSqNextReplay HumaDutCommitNoFlush HumaDutLoadHistory HumaDutBus.
From Huma Require Import HumaDutPipelineRob HumaDutStqFastTypeLink HumaDutGprOriginCommit
 HumaDutStqFastTypeQNoAVector HumaDutNpc HumaDutRetire.
Module PipelineEnable.
Import Bus StqProtocol.
Definition arithmetic x:=x mod 128=51 \/ x mod 128=19 \/ x mod 128=23 \/ x mod 128=55.
Definition other x := x mod 128<>35 /\ x mod 128<>47.
Lemma non_atomic init env s j i :
 DutTrace.legal init env s (S j) -> (i<8)%nat ->
 Priority.event (env j) (env (S j)) (fst(s j)) i -> GprOriginCommit.consistent env s j i ->
 MatchReplay.dispatched s j i mod 128<>47 -> Npc.ty (fst(s j)) i<>18.
Proof.
 intros L I E U O.
 destruct (Z.eq_dec (MatchReplay.dispatched s j i mod 128) 51) as [X|X].
 - exact (proj2 (StqFastTypeAlu.normal _ _ _ _ _ L I E U (or_introl X))).
 - pose proof (DutEdge.previous _ _ _ _ L) as P.
   destruct j as [|j].
   { destruct E as [_ [R _]]. destruct P as (m & ins & outs & rows & _ & _ & _ & _ & _ & F & _).
     discriminate (Retire.unique _ _ _ _ _ R F). }
   rewrite (GprOriginCommit.dispatched _ _ _ _ i L I E U) in X,O.
   rewrite (proj1 (SqNextReplay.event _ _ _ _ _ L E)),(StqFastTypeLink.selected _ _ _ _ _ P I).
   assert (K:StqFastTypeQNoA.obey (GprOrigin.source s (S j) i)).
   { exact (PipelineRob.row init env s (S j) _ StqFastTypeQNoA.obey StqFastTypeQNoA.zero
        (StqFastTypeQNoA.sent init env s) P). }
   pose proof (proj1 (K (conj X O))) as Y. intro M. rewrite M in Y. discriminate.
Qed.
Theorem checker18 init env s j :
 DutTrace.legal init env s (S j) -> StqFastTypeQNoA.rv32im s j ->
 let i:=Slots.slot (env (S j)) in let old:=fst(s j) in let st:=fst(s(S j)) in
 let x:=GprOriginMatch.insn (GprOrigin.source s j i) in
 (Priority.event (env j) (env (S j)) old i ->
  CsrIrq.arbitration old st /\ (LdEnable.trap old=false ->
   other x \/ (stores (LoadHistory.key x)=true /\ word old 89879=0))) ->
 PhysicalEvent.passes st 18.
Proof.
 intros L N i old st x K. apply (StoreSingle.enable _ _ _ _ L). intro E.
 destruct (K E) as [C R]. split;[exact C|]. intro T. unfold StoreSingle.control. cbv zeta. fold old st i. specialize (R T).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I. fold i in I.
 pose proof (FrontRetired.history _ _ _ _ P N) as H.
 pose proof (FrontRetired.active _ _ _ _ L E H) as B.
 pose proof (proj1 (FrontRetired.exact_word _ _ _ _ i P B)) as D.
 pose proof (SharedIssue.consistent _ _ _ _ i P (or_intror H)) as U.
 unfold x in R. rewrite <- (GprOriginCommit.dispatched _ _ _ _ i L I E U) in R.
 pose proof (proj1 (StqFastTypeNormal.exact_codes _ _ _ _ i L I E T U)) as A.
 pose proof (proj1 (SqNextReplay.event _ _ _ _ _ L E)) as Q.
 fold old i in Q. rewrite <-Q in A.
 assert (G:raw_key st i=LoadHistory.key (MatchReplay.dispatched s j i)).
 { unfold raw_key,st. rewrite (FetchLine.previous _ _ _ _ _ L I),(Sequential.instruction _ _ _ _ _ P I),D. reflexivity. }
 destruct R as [[Z O]|[F V]].
 - assert (Y:stores (LoadHistory.key (MatchReplay.dispatched s j i))=false).
   { destruct (stores (LoadHistory.key (MatchReplay.dispatched s j i))) eqn:J;[exfalso;exact (Z (StqFastTypeStore.store_opcode _ J))|reflexivity]. }
   split;[split|];[rewrite G,Y;apply Z.eqb_neq;tauto| |tauto].
   intro M. exact (False_rect _ (non_atomic _ _ _ _ _ L I E U O M)).
 - pose proof (proj2 A (StqFastTypeStore.store_opcode _ F)) as M.
   split;[split;[rewrite G,F,M;reflexivity|lia]|].
   intros _. split;[intros _;exact (CommitNoFlush.protected _ _ _ _ _ L E V)|].
   exact (NpcDeepTagUnited.ordinary _ _ _ _ _ L E T F N
      (FrontRetired.pending _ _ _ _ P (StqFastTypeQNoA.plain _ _ _ _ P N))).
Qed.
End PipelineEnable.
