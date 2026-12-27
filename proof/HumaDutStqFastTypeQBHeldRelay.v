From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutExAlu HumaDutExMulProducer HumaDutExMulRetire
 HumaDutStatusBits HumaDutArbHistory HumaDutGprData HumaDutFetchLine HumaDutCsrEvent.
From Huma Require Import HumaDutExAluEnable HumaDutExAluIssue HumaDutExAluGpr HumaDutExMulPermit
 HumaDutExMulDispatch HumaDutExMulIssue HumaDutExMulMask HumaDutExAluPath3 HumaDutExAluExecute3.
From Huma Require Import HumaDutExAluDispatch0 HumaDutExAluDispatch1 HumaDutExAluDispatch2 HumaDutExAluDispatch3
 HumaDutExMulWinner HumaDutExMulResult HumaDutExMulCapture HumaDutCapture HumaDutStqWrite HumaDutArbKill HumaDutCsrIrq HumaDutExDiv HumaDutExDivWin HumaDutExMul .
From Huma Require Import HumaDutExAluDispatch4 HumaDutExAluDispatch5 HumaDutStqFastTypeQBHeldFeedback HumaDutStqFastTypeQBHeldFirst HumaDutStqFastTypeQBHeldClass HumaDutStqFastTypeQBHeldSlice HumaDutCsrPathRowIssue HumaDutCsrPathRowLaunch HumaDutGprIqLayout HumaDutStqDataReg HumaDutStqFastTypeQBHeldDest HumaDutWbRob HumaDutWbRobPacket HumaDutWbRobRetained.

From Huma Require Import HumaDutStqFastTypeQBHeldSelectAlu HumaDutStqFastTypeQBHeldLaunch HumaDutStqFastTypeQBHeldOneIssue.
Module StqFastTypeQBHeldRelay.
Import StqFastTypeQBHeldSelectAlu StqFastTypeQBHeldOneIssue WbRobRetained.
Definition prior (s:nat->IFF) j n u k :=
 (0<k<j)%nat /\ flag (fst(s k)) (CsrPathRowLaunch.emit u)=true /\
 CsrPathRowIssue.tag (fst(s k)) u=Z.of_nat n /\
 flag (fst(s k)) (fire u)=true /\
 (forall q,(k<q<j)%nat -> flag (fst(s q)) (fire u)=false /\ flag (fst(s q)) (held u)=true) /\
 (forall q,(k<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true).
Definition recent s j n u := forall k, prior s j n u k ->
 CsrPathRowIssue.fresh s k u /\ unallocated s k j n.
Lemma projected u : (u<6)%nat -> option_map fst (nth_error (rev WbRob.mapping) u)=Some (win u).
Proof. intro U. destruct u as [|[|[|[|[|[|u]]]]]];try reflexivity;lia. Qed.
Lemma align w l r u : (u<6)%nat -> nth_error (rev WbRob.mapping) u=Some (w,(l,r)) -> w=win u.
Proof.
 intros U M. pose proof (eq_trans (eq_sym (f_equal (option_map fst) M)) (projected _ U)) as A.
 change (Some w=Some (win u)) in A. now injection A.
Qed.
Lemma lookup w l r :
 In (w,(l,r)) WbRob.mapping -> exists u,(u<6)%nat /\ w=win u /\
 nth_error (rev WbRob.mapping) u=Some (w,(l,r)).
Proof.
 intros M. apply in_rev in M. apply In_nth_error in M as [u U].
 assert (Y:nth_error (rev WbRob.mapping) u<>None) by (intro X;discriminate (eq_trans (eq_sym U) X)).
 assert (B:(u<6)%nat) by exact (proj1 (nth_error_Some (rev WbRob.mapping) u) Y).
 exists u. split;[exact B|]. split;[|exact U].
 exact (align _ _ _ _ B U).
Qed.
Lemma active d st w l r :
 observed d st -> In (w,(l,r)) WbRob.mapping -> WbRob.enabled st w=true ->
 flag st (id (WbRob.live w))=true.
Proof.
 intros H M S. destruct (WbRob.wiring _ _ _ M) as (_&_&V&U&C&_).
 pose proof (tap_bit d st H _ _ _ V) as X.
 assert (G : PhysicalGuard.read d st (id (WbRob.unblocked w)) true).
 { apply (compute d st H _ _ _ _ _ _ U). reflexivity. }
 unfold WbRob.enabled in S. rewrite (ReadRoute.bit_value _ _ _ _
   (gate_and _ _ H _ _ _ _ _ _ _ C X G)),andb_true_iff in S. exact (proj1 S).
Qed.
Lemma high d st p :
 observed d st -> ExAluEnable.wired p -> flag st (id (ExAluEnable.en p))=true ->
 flag st (id (ExAluEnable.valid p))=true.
Proof.
 intros H (_&_&_&V&_&_&_&_&_&_&_&_&Y&G&A).
 exact (StqFastTypeQBHeldFeedback.enabled _ _ H _ _ _ (L 53168 288 67) _ A (width_of _ _ _ Y)
    (width_of _ _ _ G) Y V ltac:(vm_compute;auto)).
Qed.

Lemma wiring_at u : (u<6)%nat -> exists l r, In (win u,(l,r)) WbRob.mapping.
Proof.
 intro U. assert (X: (u < List.length (rev WbRob.mapping))%nat) by exact U.
  pose proof (proj2 (nth_error_Some (rev WbRob.mapping) u) X) as P.
 destruct (nth_error (rev WbRob.mapping) u) as [[w [l r]]|] eqn:E;[|exfalso;apply P;reflexivity].
 exists l,r. apply in_rev. rewrite <- (align _ _ _ _ U E). exact (nth_error_In _ u E).
Qed.
Lemma ready d st u : observed d st -> (u<6)%nat -> done st u ->
 flag st (id (WbRob.live (win u)))=true.
Proof.
 intros H U [E _]. destruct (wiring_at u U) as (l&r&M). exact (active _ _ _ _ _ H M E).
Qed.
Theorem launch init env s j n u :
 DutTrace.legal init env s j -> (0<j)%nat -> (u<6)%nat -> done (fst(s j)) u ->
 WbRob.rob_idx (fst(s j)) (win u)=Z.of_nat n ->
 exists k, prior s j n u k /\ StqFastTypeQBHeldDest.dest (fst(s k)) u=WbRob.regtag (fst(s j)) (win u).
Proof.
 intros L J U E N.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (StqFastTypeQBHeldSelectAlu.path _ _ H _ U (ready _ _ _ H U E) (proj2 E))
  as (p&path&f&t&r&block&C&A&B&V&W&Z).
 destruct (StqFastTypeQBHeldLaunch.launch _ _ _ _ _ _ _ _ _ _ _ L J C (high _ _ _ H (proj1 C) V))
   as (k&K&F&Y&T&R&D&G).
 rewrite A in D,G. rewrite B in G.
 exists k. split;[|exact (eq_trans (eq_sym T) (eq_sym Z))].
 exact (conj K (conj F (conj (eq_trans (eq_sym Y) (eq_trans (eq_sym W) N))
    (conj D (conj G R))))).
Qed.
Theorem issued init env s j n u :
 DutTrace.legal init env s j -> (0<j)%nat -> (u<6)%nat -> done (fst(s j)) u ->
 WbRob.rob_idx (fst(s j)) (win u)=Z.of_nat n -> recent s j n u ->
 exists k, emission s j n k u /\ prior s j n u k /\
 StqFastTypeQBHeldDest.dest (fst(s k)) u=WbRob.regtag (fst(s j)) (win u).
Proof.
 intros L J U E N R.
 destruct (launch _ _ _ _ _ _ L J U E N) as (k&P&T). exists k. split;[|exact (conj P T)].
 specialize (R _ P). destruct P as (K&F&A&_). split;[lia|exact (conj U (conj F (conj A R)))].
Qed.
End StqFastTypeQBHeldRelay.
