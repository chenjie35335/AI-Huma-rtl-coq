From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutPc HumaDutLdEnable HumaDutLdTrace
  HumaDutSlotsBank2 HumaDutCapture2 HumaDutStqTrace HumaDutStqProtocol
  HumaDutStqCommit HumaStore HumaDutReadRoute.
Import LoadLogic.
From Huma Require Import HumaDutWalkPorts HumaDutNpcRob.
From Huma Require Import HumaDutNpc HumaDutNpcCert HumaDutNpcTrace
 HumaDutMemoryValid HumaDutReclaim HumaDutSlotsBank0 HumaDutCapture0 HumaDutContNextPrefix.
Import MemoryValid.
From Huma Require Import HumaDutContNextGate.
Import ContGate.
From Huma Require Import HumaDutContNextSame HumaDutMatchSource HumaDutMatchFront
 HumaDutMatchFtqRead HumaDutPclenShared HumaDutMatchDiagJoint HumaDutMatchDiagVa
 HumaDutMatchDiagField HumaDutMatchDiagTrace HumaDutMatchDiagAll HumaDutStq HumaDutEnvironment.
From Huma Require Import HumaDutContNextHistory HumaDutContAdjacent.
Module ContLast.
Import ContHistory.
Definition final st n i :=
 (i<n)%nat /\ active st i=true /\ forall l,(i<l<n)%nat -> active st l=false.
Definition idle st n := forall l,(l<n)%nat -> active st l=false.
Definition latest (s:nat->IFF) j t i :=
 (t<j)%nat /\ rst (fst (s t))=true /\ final (fst (s t)) 8 i /\
 forall k,(t<k<j)%nat -> rst (fst (s k))=true /\ idle (fst (s k)) 8.
Lemma idle_result st n old : idle st n -> replay st n old=old.
Proof.
 induction n as [|n IH];intro A;[reflexivity|]. cbn [replay]. rewrite A by lia.
 apply IH. intros l L. apply A;lia.
Qed.
Lemma final_result st n i old : final st n i -> replay st n old=(1,Npc.result st i).
Proof.
 induction n as [|n IH];intros [I [A B]];[lia|]. cbn [replay].
 destruct (Nat.eq_dec i n) as [->|N];[now rewrite A|].
 rewrite B by lia. apply IH. split;[lia|]. split;[exact A|]. intros;apply B;lia.
Qed.
Lemma classify st n : idle st n \/ exists i,final st n i.
Proof.
 induction n as [|n IH];[left;intros l L;lia|].
 destruct (active st n) eqn:A.
 - right. exists n. split;[lia|]. split;[exact A|]. intros;lia.
 - destruct IH as [E|[i [I [B C]]]].
   + left. intros l L. destruct (Nat.eq_dec l n) as [->|N];[exact A|apply E;lia].
   + right. exists i. split;[lia|]. split;[exact B|].
     intros l L. destruct (Nat.eq_dec l n) as [->|N];[exact A|apply C;lia].
Qed.
Lemma lookup s j t i : latest s j t i -> history s j=(1,Npc.result (fst (s t)) i).
Proof.
 induction j as [|j IH];intros [T [R [F H]]];[lia|].
 cbn [history]. destruct (Nat.eq_dec t j) as [->|N].
 - rewrite R. now apply final_result.
 - destruct (H j ltac:(lia)) as [A B]. rewrite A,idle_result by exact B.
   apply IH. split;[lia|]. refine (conj R (conj F _)). intros;apply H;lia.
Qed.
Lemma seen_before s j : fst (history s j)=1 -> exists t i,latest s j t i.
Proof.
 induction j as [|j IH];[discriminate|]. cbn [history].
 destruct (rst (fst (s j))) eqn:A;[|discriminate].
 destruct (classify (fst (s j)) 8) as [E|[i F]].
 - rewrite idle_result by exact E. intro S0. destruct (IH S0) as [t [i [T [R [F H]]]]].
   exists t,i. split;[lia|]. refine (conj R (conj F _)).
   intros k K. destruct (Nat.eq_dec k j) as [->|N];[auto|apply H;lia].
 - intro. exists j,i. split;[lia|]. refine (conj A (conj F _)). intros;lia.
Qed.
Definition link env s j :=
 let st:=fst (s j) in rst st=true -> active st O=true ->
 forall t i, latest s j t i -> ContAdjacent.at_pc env s j O=Npc.result (fst (s t)) i.
Theorem equivalent start env s j :
 DutTrace.legal start env s j -> MatchSource.diagnostics env s j ->
 (diagnostic (fst (s j)) 71 <-> link env s j).
Proof.
 intros L D. rewrite (ContHistory.on_trace _ _ _ _ L).
 destruct (ContGate.context _ _ _ _ L) as (d & H & _ & R).
 change (DutTrace.signal (env j) reset_n_id 1 (Z.b2z (rst (fst (s j))))) in R.
 split.
 - intros B X A t i T. assert (Z0:DutTrace.signal (env j) reset_n_id 1 1) by exact (eq_ind _ (fun b=>DutTrace.signal (env j) reset_n_id 1 (Z.b2z b)) R _ X). apply Z.eqb_eq in A.
   rewrite <- (ContAdjacent.at_cur _ _ _ O ltac:(lia) D (conj Z0 A)).
   specialize (B X (proj2 (Z.eqb_eq _ _) A)). rewrite (lookup _ _ _ _ T) in B. exact (B eq_refl).
 - intros B X A Y. destruct (seen_before _ _ Y) as [t [i T]].
   specialize (B X A t i T). assert (Z0:DutTrace.signal (env j) reset_n_id 1 1) by exact (eq_ind _ (fun b=>DutTrace.signal (env j) reset_n_id 1 (Z.b2z b)) R _ X). apply Z.eqb_eq in A.
   rewrite (ContAdjacent.at_cur _ _ _ O ltac:(lia) D (conj Z0 A)),(lookup _ _ _ _ T). exact B.
Qed.
End ContLast.
