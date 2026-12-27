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
From Huma Require Import HumaDutEdge HumaDutRobDoneBase.

From Huma Require Import HumaDutWbRobEnqueue HumaDutRobDoneEnqueue HumaDutRobDoneHistory.

From Huma Require Import HumaDutWbRobEnqueue.

From Huma Require Import HumaDutRobDoneHistory HumaDutStqFastTypeQBBirth.

From Huma Require Import HumaDutStqFastTypeQBOrder HumaDutStqFastTypeQRAge HumaDutStqFastTypeQRing
 HumaDutRobDoneCapacity.

From Huma Require Import HumaDutNpcDeepTagOrder HumaDutWbRobGeneration HumaDutRobDonePhysical 
 HumaDutFrontRetired HumaDutStqFastTypeQNoA HumaDutSharedIssue HumaDutRobDoneSpan
 HumaDutContNextGate HumaDutCsrPathIqOrdered HumaDutRetire.
Module PipelineAdjacentRob.
Import StqFastTypeQRing StqFastTypeQRAge StqFastTypeQBBirth RobEnqueue RobCapacity NpcDeepTagOrder.
Definition relation (s:nat->IFF) r a b t m :=
 (a=t /\ (b<m)%nat /\ rank (fst(s a)) m=rank (fst(s a)) b+1) \/
 ((a<t)%nat /\ rank (fst(s t)) m=0 /\ age (fst(s t)) r+1=Done.count (fst(s t))).
Lemma neighbor init env s q r n a b t m :
 DutTrace.legal init env s q -> branch env s q r a b -> branch env s q n t m ->
 age (fst(s q)) n=age (fst(s q)) r+1 -> relation s r a b t m.
Proof.
 induction q as [|q IH];intros L [C G] [D T] V.
 { destruct C as [A _]. lia. }
 pose proof (ordered init env s (S q) r n a b t m L (conj C G) (conj D T) ltac:(lia)) as Order.
 unfold StqFastTypeQBOrder.younger in Order.
 pose proof (proj1 C) as A. pose proof (proj1 D) as B.
 destruct (proj1 (proj2 C) q ltac:(lia)) as (K&F&R).
 pose proof (proj2 (proj2 (proj1 (proj2 D) q ltac:(lia)))) as N.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (advance _ _ _ _ _ L K F R) as [[[M [Y [U _]]] _] [X _]].
 pose proof (proj1 (proj2 (advance _ _ _ _ _ L K F N))) as Z.
 assert (O:age (fst(s q)) n=age (fst(s q)) r+1) by lia.
 destruct (Nat.eq_dec t q) as [E|E].
 2:{ exact (IH P (conj (previous _ _ _ _ _ C ltac:(lia)) G)
      (conj (previous _ _ _ _ _ D ltac:(lia)) T) O). }
 subst t. destruct (Frame.at_edge _ _ _ _ P) as [d H].
 rewrite (fresh _ _ _ _ H Y U T) in O.
 destruct (Nat.eq_dec a q) as [E|E].
 - subst a. rewrite (fresh _ _ _ _ H Y U G) in O. left. repeat split;lia.
 - destruct q;[lia|].
   pose proof (proj2 (proj2 (proj1 (proj2 C) q ltac:(lia)))) as R0.
   pose proof (proj1 (place _ _ Y R0)). destruct (position _ _ H _ (proj1 T)).
   right. repeat split;lia.
Qed.
Theorem pair init env s j i :
 DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j -> (S i<8)%nat ->
 let st:=fst(s j) in ContGate.rst st=true -> ContGate.active st (S i)=true ->
 exists t m u l,
 WbRobGeneration.origin env s j (RobPhysical.index st i) t m /\
 WbRobGeneration.origin env s j (RobPhysical.index st (S i)) u l /\
 relation s (RobPhysical.index st i) (S t) m (S u) l.
Proof.
 intros L N I st R A.
 destruct (ContGate.context _ _ _ _ L) as (d&H&_&X).
 fold st in X. rewrite R in X.
 assert (J:(0<j)%nat).
 { destruct j; [|lia].
   destruct L as (k & ins & outs & rows & _ & _ & _ & _ & _ & Z & _).
   discriminate (Retire.unique _ _ _ _ _ X Z). }
 unfold ContGate.active in A. apply Z.eqb_eq in A.
 pose proof (proj1 (proj2 (RobSpan.spec _ _ H) (S i)) A) as B.
 pose proof (SharedIssue.redirects _ _ _ _ L (or_intror (FrontRetired.history _ _ _ _ L N))) as W.
 destruct (CsrPathIqOrdered.entry _ _ _ _ i L (conj J (Nat.lt_trans i (S i) _ (Nat.lt_succ_diag_r i) B))) as [P E].
 destruct (CsrPathIqOrdered.entry _ _ _ _ (S i) L (conj J B)) as [Q D].
 destruct (WbRobGeneration.source _ _ _ _ _ L (RobHistory.resident_source _ _ _ _ _ L J W P)) as (t&m&F).
 destruct (WbRobGeneration.source _ _ _ _ _ L (RobHistory.resident_source _ _ _ _ _ L J W Q)) as (u&l&G).
 exists t,m,u,l. refine (conj F (conj G _)).
 exact (neighbor init env s j (RobPhysical.index (fst(s j)) i) (RobPhysical.index (fst(s j)) (S i)) (S t) m (S u) l L F G ltac:(lia)).
Qed.
End PipelineAdjacentRob.
