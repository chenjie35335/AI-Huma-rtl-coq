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

From Huma Require Import HumaDutPipelineAdjacentRob HumaDutContLast HumaDutRobDoneOccupancy
 HumaDutWbRobRetained HumaDutRobDonePhysical HumaDutBus HumaDutLoadCore HumaDutEdgeRetire.
Module PipelineCrossRob.
Import StqFastTypeQRing StqFastTypeQRAge StqFastTypeQBBirth RobEnqueue RobCapacity NpcDeepTagOrder.
Lemma active init env s j i:
 DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j ->
 ContGate.rst (fst(s j))=true -> ContGate.active (fst(s j)) i=true ->
 (0<j)%nat /\ let n:=RobPhysical.index (fst(s j)) i in
 age (fst(s j)) n=Z.of_nat i /\ exists a m,WbRobGeneration.origin env s j n a m.
Proof.
 intros L N R A.
 destruct (ContGate.context _ _ _ _ L) as (d&H&_&X). rewrite R in X.
 assert (J:(0<j)%nat).
 { destruct j; [|lia].
   destruct L as (k & ins & outs & rows & _ & _ & _ & _ & _ & Z & _).
   discriminate (Retire.unique _ _ _ _ _ X Z). }
 unfold ContGate.active in A. apply Z.eqb_eq in A.
 pose proof (proj1 (proj2 (RobSpan.spec _ _ H) i) A) as B.
 pose proof (SharedIssue.redirects _ _ _ _ L (or_intror (FrontRetired.history _ _ _ _ L N))) as W.
 destruct (CsrPathIqOrdered.entry _ _ _ _ i L (conj J B)) as [P E].
 split;[exact J|]. split;[exact E|].
 exact (WbRobGeneration.source _ _ _ _ _ L (RobHistory.resident_source _ _ _ _ _ L J W P)).
Qed.
Lemma number d st i: observed d st -> ContLast.final st 8 i -> RobOccupancy.used st=Z.of_nat i+1.
Proof.
 intros H [I [A T]]. destruct (RobSpan.spec _ _ H) as [W V].
 unfold ContGate.active in *. apply Z.eqb_eq in A. apply V in A.
 unfold RobOccupancy.used. destruct (Nat.lt_ge_cases (S i) (RobSpan.count st)) as [D|D];[|lia].
 specialize (T (S i) ltac:(lia)). rewrite (proj2 (V _) D),Z.eqb_refl in T. discriminate.
Qed.
Lemma skip d st:observed d st -> ContLast.idle st 8 -> RobOccupancy.used st=0.
Proof.
 intros H X. specialize (X O ltac:(lia)). unfold ContGate.active in X.
 destruct (RobSpan.spec _ _ H) as [W V]. unfold RobOccupancy.used.
 destruct (Nat.lt_ge_cases O (RobSpan.count st)) as [D|D];[|lia].
 rewrite (proj2 (V _) D),Z.eqb_refl in X. discriminate.
Qed.
Lemma rewind init env s j t i r n a m b l:
 DutTrace.legal init env s j -> ContLast.latest s j t i ->
 branch env s t r a m -> branch env s j n b l ->
 age (fst(s t)) r=Z.of_nat i -> age (fst(s j)) n=0 ->
 ((b<t)%nat /\ PipelineAdjacentRob.relation s r a m b l) \/
 ((t<=b)%nat /\ rank (fst(s b)) l=0 /\ Done.count (fst(s b))=RobOccupancy.used (fst(s b))).
Proof.
 induction j as [|j IH];intros L [J [R [F W]]] B [C Y] E Z;[lia|].
 pose proof (proj1 C) as K. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 destruct (proj1 (proj2 C) j ltac:(lia)) as (Pow&Fl&Res).
 destruct (advance _ _ _ _ _ L Pow Fl Res) as [[[M [V [U _]]] _] [O _]].
 destruct (Nat.eq_dec b j) as [->|D].
 - right. split;[lia|].
   rewrite (fresh _ _ _ _ H V U Y) in O.
   pose proof (proj1 (position _ _ H _ (proj1 Y))). unfold bounded in U. lia.
 - pose proof (conj (previous _ _ _ _ _ C ltac:(lia)) Y) as T.
   destruct (Nat.eq_dec t j) as [->|Q].
   + left. split;[lia|]. pose proof (number _ _ _ H F).
     exact (PipelineAdjacentRob.neighbor _ _ _ _ _ _ _ _ _ _ P B T ltac:(lia)).
   + pose proof (skip _ _ H (proj2 (W j ltac:(lia)))).
     apply (IH P);[split;[lia|];split;[exact R|];split;[exact F|];intros;apply W;lia|exact B|exact T|exact E|lia].
Qed.
Theorem pair init env s j t i :
 DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j ->
 ContGate.rst (fst(s j))=true -> ContGate.active (fst(s j)) O=true ->
 ContLast.latest s j t i ->
 let r:=RobPhysical.index (fst(s t)) i in let n:=RobPhysical.index (fst(s j)) O in
 exists a m b l,WbRobGeneration.origin env s t r a m /\ WbRobGeneration.origin env s j n b l /\
 (((S b<t)%nat /\ PipelineAdjacentRob.relation s r (S a) m (S b) l) \/
 ((t<=S b)%nat /\ rank (fst(s(S b))) l=0 /\ Done.count (fst(s(S b)))=RobOccupancy.used (fst(s(S b))))).
Proof.
 intros L N R A Last r n.
 destruct (active _ _ _ _ _ L N R A) as (_&Z&b&l&Y).
 destruct Last as (J&G&F&T).
 destruct (active init env s t i (WbRobRetained.prefix _ _ _ _ t L ltac:(lia))
     ltac:(intros x k B;apply N;lia) G (proj1 (proj2 F))) as (_&E&a&m&B).
 exists a,m,b,l. split;[exact B|]. split;[exact Y|].
 exact (rewind _ _ _ _ t i r n (S a) m (S b) l L (conj J (conj G (conj F T))) B Y E Z).
Qed.
End PipelineCrossRob.
