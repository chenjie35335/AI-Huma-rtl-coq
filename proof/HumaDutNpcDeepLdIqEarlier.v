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

From Huma Require Import HumaDutStqFastTypeQBHeldOneIssue HumaDutStqFastTypeQBHeldSelectAlu.

From Huma Require Import HumaDutStqFastTypeQBHeldSlow HumaDutExDiv HumaDutExDivWin.

From Huma Require Import HumaDutCsrNormalSlotGate.
From Huma Require Import HumaDutNpcDeepLdIqSerial HumaDutNpcDeepLdIqSplit HumaDutNpcDeepLdIqLong
 HumaDutStqFastTypeQBHeldGap.
From Huma Require Import HumaDutNpcDeepLdIqTicket HumaDutStqFastTypeQBHeldChain HumaDutExDiv
 HumaDutExDivWin HumaDutStqFastTypeQBHeldDiv.
Module NpcDeepLdIqEarlier.
Import NpcDeepLdIqTicket WbRobRetained.
Import StqFastTypeQBHeldOneIssue StqFastTypeQBHeldSlow StqFastTypeQBHeldSelectAlu NpcDeepLdIqLong.

Lemma incompatible init env s j n u k p:
 DutTrace.legal init env s j -> (k<p<j)%nat -> (u<6)%nat ->
 circuit s j n u k -> circuit s p n u k -> WbRob.enabled (fst(s p)) (win u)=true -> False.
Proof.
 intros L P U C D E.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ k L ltac:(lia))) as [d H].
 assert (Fast:flag (fst(s k)) (fire u)=true -> slow (fst(s j)) u \/ slow (fst(s p)) u ->
            chrono s j u k \/ chrono s p u k -> False).
 { intros A B G.
   assert (T:(u<4)%nat).
   { destruct u as [|[|[|[|u]]]];try lia;destruct B as [B|B];contradiction. }
   destruct G as [[G _]|[G _]];rewrite (NpcDeepLdIqSplit.single _ _ H u T G) in A;discriminate. }
 destruct C as [[X A]|[[X [F Y]]|[I [X [F Y]]]]];destruct D as [[Z B]|[[Z [G V]]|[I0 [Z [G V]]]]].
 - exact (StqFastTypeQBHeldGap.blocked _ _ _ _ _ _ _ _ L U A P (conj E Z)).
 - destruct A as (_&_&_&A&_). apply (Fast A);[now right|right;exact (conj G V)].
 - subst u. destruct A as (_&_&_&A&_). change (flag (fst(s k)) 52756=true) in A.
   rewrite (NpcDeepLdIqSplit.serial _ _ H G) in A. discriminate.
 - destruct B as (_&_&_&B&_). apply (Fast B);[now left|left;exact (conj F Y)].
 - destruct Y as [_ Y]. destruct V as [_ V]. pose proof (prefix _ _ _ _ (S p) L ltac:(lia)) as T.
   destruct u as [|[|[|[|u]]]];cbn in Y,V;try lia;try contradiction.
   + exact (Bool.diff_true_false (eq_trans (eq_sym (Y p P)) (StqFastTypeQBHeldDiv.idle _ _ _ _ _ _ T ExDiv.checked0 ExDivWin.checked0 Z))).
   + exact (Bool.diff_true_false (eq_trans (eq_sym (Y p P)) (StqFastTypeQBHeldDiv.idle _ _ _ _ _ _ T ExDiv.checked1 ExDivWin.checked1 Z))).
 - subst u. change (flag (fst(s k)) 52741=true) in F. rewrite (NpcDeepLdIqSerial.separate _ _ H G) in F. discriminate.
 - subst u. destruct B as (_&_&_&B&_). change (flag (fst(s k)) 52756=true) in B.
   rewrite (NpcDeepLdIqSplit.serial _ _ H F) in B. discriminate.
 - subst u. change (flag (fst(s k)) 52741=true) in G. rewrite (NpcDeepLdIqSerial.separate _ _ H F) in G. discriminate.
 - destruct (Frame.at_edge _ _ _ _ L) as [e R].
   exact (NpcDeepLdIqSerial.prior _ _ _ _ L (CsrNormalSlotGate.live _ _ R (proj1 X)) p ltac:(lia) Z).
Qed.
Theorem origin init env s j n u:
 DutTrace.legal init env s j -> (0<j)%nat -> (n<128)%nat -> (u<6)%nat ->
 WbRob.enabled (fst(s j)) (win u)=true -> WbRob.rob_idx (fst(s j)) (win u)=Z.of_nat n ->
 StqFastTypeQBHeldChain.earlier circuit s j -> StqFastTypeQBHeldChain.origin circuit s j n u.
Proof.
 intros L J N U E X A.
 destruct (NpcDeepLdIqTicket.origin _ _ _ _ _ _ L J U E X) as (k&C&M&R).
 exists k. split;[exact C|]. split;[exact M|]. split;[exact R|].
 intros p P F Y W.
 destruct (A p n u ltac:(lia) N U F Y) as (a&B&G).
 destruct (unique _ _ _ _ _ _ _ _ _ (prefix _ _ _ _ p L ltac:(lia)) N G W) as [T _]. subst a.
 exact (incompatible _ _ _ _ _ _ _ _ L P U C B F).
Qed.
End NpcDeepLdIqEarlier.
