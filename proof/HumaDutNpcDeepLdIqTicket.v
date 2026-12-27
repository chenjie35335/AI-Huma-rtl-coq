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
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutWbRob.

From Huma Require Import HumaDutStqFastTypeQBHeldDest HumaDutStqFastTypeQBHeldRelay
 HumaDutStqFastTypeQBHeldSelectAlu.

From Huma Require Import HumaDutStqFastTypeQBHeldDelivery HumaDutStqFastTypeQBHeldCsr.

From Huma Require Import HumaDutStqFastTypeQBHeldSlow.

From Huma Require Import HumaDutStqFastTypeQBHeldLong HumaDutCsrNormalSlotHistory
 HumaDutCsrNormalSlotMux HumaDutCsrNormalSlotGate HumaDutCsrPathRowCsr HumaDutCsrNormalIssue
 HumaDutCsrPathSerialLive HumaDutCsrPathDstSlot.
From Huma Require Import HumaDutNpcDeepLdIqSerial HumaDutNpcDeepLdIqLong HumaDutNpcDeepLdIqBusy
 HumaDutNpcDeepLdIqProduct.
Module NpcDeepLdIqTicket.
Import StqFastTypeQBHeldDelivery StqFastTypeQBHeldSlow StqFastTypeQBHeldSelectAlu
 StqFastTypeQBHeldRelay StqFastTypeQBHeldLong NpcDeepLdIqLong.
Definition circuit (s:nat->IFF) j n u k :=
 (selected (fst(s j)) u /\ prior s j n u k) \/
 (slow (fst(s j)) u /\ chrono s j u k) \/
 (u=O /\ NpcDeepLdIqSerial.taken (fst(s j)) /\ CsrNormalSlotMux.load (fst(s k))=true /\ k=CsrNormalSlotHistory.last_load s j).
Lemma extended init env s j u : DutTrace.legal init env s j -> (0<j)%nat ->
 slow (fst(s j)) u -> NpcDeepLdIqLong.picked s j u.
Proof.
 intros L J S. destruct u as [|[|[|[|u]]]].
 - exact (NpcDeepLdIqProduct.M0.trace _ _ _ _ L J S).
 - exact (NpcDeepLdIqBusy.div0 _ _ _ _ L J S).
 - exact (NpcDeepLdIqProduct.M2.trace _ _ _ _ L J S).
 - exact (NpcDeepLdIqBusy.div1 _ _ _ _ L J S).
 - contradiction.
Qed.
Lemma csr init env s j : DutTrace.legal init env s j -> (0<j)%nat ->
 ~selected (fst(s j)) O -> ~slow (fst(s j)) O -> exists k, circuit s j (Z.to_nat (WbRob.rob_idx (fst(s j)) (win O))) O k /\
 start s j (Z.to_nat (WbRob.rob_idx (fst(s j)) (win O))) O k /\
 StqFastTypeQBHeldDest.dest (fst(s k)) O=WbRob.regtag (fst(s j)) (win O).
Proof.
 intros L J X N. set (st:=fst(s j)) in *.
 assert (M:flag st 56672=false) by (destruct (flag st 56672) eqn:Q;[contradiction (N Q)|reflexivity]).
 assert (C:flag st 52768=true) by (destruct (flag st 52768) eqn:Q;[reflexivity|exfalso;apply X;split;[exact M|now left]]).
 assert (A:flag st 52753=false) by (destruct (flag st 52753) eqn:Q;[exfalso;apply X;split;[exact M|now right]|reflexivity]).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (CsrNormalSlotGate.live _ _ H C) as V.
 destruct (CsrPathRowCsr.past_issue _ _ _ _ L ltac:(lia) V) as [P [B Y]].
 pose proof (proj2 (CsrPathDstSlot.past _ _ _ _ L ltac:(lia) V)) as D.
 pose proof (CsrPathSerialLive.recent _ _ _ _ L V) as R.
 destruct (StqFastTypeQBHeldCsr.slot _ _ H C A M) as [I G]. 
 set (q:=CsrNormalSlotHistory.last_load s j) in *.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ q L ltac:(lia))) as [e Z].
 pose proof (eq_trans (eq_sym (CsrNormalIssue.accepted _ _ Z)) B) as E.
 exists q. split;[right;right;exact (conj eq_refl (conj (conj C (conj A M)) (conj B eq_refl)))|]. unfold st. rewrite I,Y,G,D. split;[|reflexivity]. split;[exact P|]. split;[exact (proj1 (proj1 (andb_true_iff _ _) E))|].
 split.
 - rewrite Z2Nat.id;[reflexivity|exact (proj1 (bitSlice_bounds 19 26 _))].
 - intros p U. exact (proj2 (proj2 (R p U))).
Qed.

Lemma origin init env s j u n :
 DutTrace.legal init env s j -> (0<j)%nat -> (u<6)%nat ->
 WbRob.enabled (fst(s j)) (win u)=true -> WbRob.rob_idx (fst(s j)) (win u)=Z.of_nat n ->
 exists k,circuit s j n u k /\ start s j n u k /\ StqFastTypeQBHeldDest.dest (fst(s k)) u=WbRob.regtag (fst(s j)) (win u).
Proof.
 intros L J U E N. destruct (decide (fst(s j)) u) as [A|A].
 - destruct (launch _ _ _ _ _ _ L J U (conj E A) N) as (k&P&Y).
   exists k. split;[now left|]. destruct P as [K [F [X [_ [_ R]]]]]. exact (conj (conj K (conj F (conj X R))) Y).
 - assert (B:slow (fst(s j)) u \/ (u=O /\ ~slow (fst(s j)) O)).
   { destruct u as [|[|[|[|u]]]].
     - destruct (flag (fst(s j)) 56672) eqn:Q;[now left|right;split;[reflexivity|unfold slow;congruence]].
     - left. unfold slow. destruct (flag (fst(s j)) 56811) eqn:Q;[reflexivity|contradiction (A Q)].
     - left. unfold slow. destruct (flag (fst(s j)) 56756) eqn:Q;[reflexivity|contradiction (A Q)].
     - left. unfold slow. destruct (flag (fst(s j)) 56890) eqn:Q;[reflexivity|contradiction (A Q)].
     - contradiction (A I). }
   destruct B as [B|[-> B]].
   + pose proof (extended _ _ _ _ _ L J B) as D. unfold NpcDeepLdIqLong.picked in D. cbv zeta in D.
     rewrite N,Nat2Z.id in D. destruct D as (k&C&W). exists k. split;[now right;left|exact W].
   + pose proof (csr _ _ _ _ L J A B) as D. rewrite N,Nat2Z.id in D. exact D.
Qed.
End NpcDeepLdIqTicket.
