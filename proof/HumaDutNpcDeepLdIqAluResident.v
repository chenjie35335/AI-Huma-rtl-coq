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

From Huma Require Import HumaDutStqFastTypeQBHeldOneIssue.

From Huma Require Import HumaDutCsrNormalSlotGate.
From Huma Require Import HumaDutNpcDeepLdIqSerial HumaDutNpcDeepLdIqSplit
 HumaDutStqFastTypeQBHeldGap.
From Huma Require Import HumaDutNpcDeepLdIqTicket.
From Huma Require Import HumaDutStqFastTypeQBHeldRelay HumaDutStqFastTypeQBHeldSpan
 HumaDutStqFastTypeQBHeldCover HumaDutStqFastTypeQBHeldWaiting HumaDutPipelineRecovery
 HumaDutPipelineHold HumaDutStqFastTypeQBHeldMaskAlu HumaDutStqFastTypeQBHeldLong
 HumaDutStqFastTypeQBHeldBefore HumaDutStqFastTypeQBHeldIntSafe HumaDutStqFastTypeQBHeldDest
 HumaDutStqFastTypeQBWakeStart HumaDutMatchDecodeBus HumaDutWbRobCommit HumaDutStateNextLocal
 HumaDutRobDoneIndex HumaDutStqFastGate HumaDutStqDataMerge HumaDutNpcDeepLdIqAluFeed.
From Huma Require Import HumaDutCsrPathRowIssue HumaDutPipelineSerial HumaDutCsrNormalIssue HumaDutCsrPathSerialLive
 HumaDutCsrNormalSlotHistory HumaDutCsrNormalSlotMux HumaDutCsrPathRowCsr HumaDutCsrPathDstSlot.
Module NpcDeepLdIqAluResident.
Import CsrNormalSlotHistory CsrNormalSlotGate CsrNormalSlotMux.
Definition origin s j n u k :=
 StqFastTypeQBHeldRelay.prior s j n u k \/
 (u=O /\ occupied (fst(s j))=true /\ load (fst(s k))=true /\ k=last_load s j).

Import WbRobRetained StqFastTypeQBHeldOneIssue StqFastTypeQBHeldSpan StqFastTypeQBHeldWaiting
 StqFastTypeQBHeldCover StqFastTypeQBHeldBefore.
Lemma alone init env s j n u k :
 DutTrace.legal init env s j -> covers env s j -> (n<128)%nat -> (u<6)%nat ->
 origin s j n u k -> singular s j n u k.
Proof.
 intros L [B [P _]] N U A p T E X W.
 destruct (PipelineRecovery.ticket _ _ _ _ L B) as [Launch Guard].
 destruct (maintained NpcDeepLdIqTicket.circuit init env s j L B P Launch Guard p n u ltac:(lia) N U E X)
    as (a&D&_&_&_&Em).
 destruct (unique _ _ _ _ _ _ _ _ _ (prefix _ _ _ _ p L ltac:(lia)) N Em W) as [-> _].
 destruct A as [A|[-> [V [Load J]]]].
 2:{ destruct D as [[_ (_&_&_&G&_)]|[[_ [G _]]|[_ [G _]]]].
     - destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ k L ltac:(lia))) as [d H].
       change (flag (fst(s k)) 52756=true) in G.
       rewrite (NpcDeepLdIqSplit.serial _ _ H Load) in G. discriminate.
     - destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ k L ltac:(lia))) as [d H].
       change (flag (fst(s k)) 52741=true) in G.
       rewrite (NpcDeepLdIqSerial.separate _ _ H Load) in G. discriminate.
     - exact (NpcDeepLdIqSerial.prior _ _ _ _ L V p ltac:(lia) G). }
 destruct D as [[Y _]|[[Y [F _]]|[-> [_ [F _]]]]].
 - exact (StqFastTypeQBHeldGap.blocked _ _ _ _ _ _ _ _ L U A T (conj E Y)).
 - destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ k L ltac:(lia))) as [d H].
   assert (Q:(u<4)%nat) by (destruct u as [|[|[|[|u]]]];try lia;contradiction).
   destruct A as (_&_&_&G&_). rewrite (NpcDeepLdIqSplit.single _ _ H u Q F) in G. discriminate.
 - destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ k L ltac:(lia))) as [d H].
   destruct A as (_&_&_&G&_). change (flag (fst(s k)) 52756=true) in G.
   rewrite (NpcDeepLdIqSplit.serial _ _ H F) in G. discriminate.
Qed.
Lemma resident init env s j n u k :
 DutTrace.legal init env s j -> covers env s j -> (n<128)%nat -> (u<6)%nat ->
 origin s j n u k -> StqFastTypeQBHeldLong.start s j n u k -> MatchDecodeBus.powered (env j)=true ->
 emission s j n k u /\ StateNextLocal.active (fst(s j)) n /\
 Z.testbit (RobIndex.phy_pending (fst(s j)) n) 0=true.
Proof.
 intros L C N U Y T Power.
 pose proof (alone _ _ _ _ _ _ _ L C N U Y) as M.
 destruct C as (B&P&O&I&_). specialize (I n N).
 pose proof T as (K&E&X&R).
 pose proof (prefix _ _ _ _ k L ltac:(lia)) as Lk.
 pose proof (power _ _ _ _ Lk (R k ltac:(lia))) as V.
 destruct (before init env s k u n Lk (proj1 K) U N E X V
   ltac:(intros a b c d h;apply O;lia) (StqFastTypeQBHeldIntSafe.safe init env s k n u Lk (proj1 K) N U E X
      ltac:(intros a i h;apply B;lia) ltac:(intros a h;apply P;lia)) ltac:(intros a b h;apply I;lia)) as [Fr [Liv Pen]].
 assert (D:guard s j n k).
 { destruct Y as [Y|[-> [Valid [Load Age]]]].
   2:exact (PipelineSerial.guard _ _ _ _ _ _ L Valid Load Age T).
   intros p Q Un _ _. split;[exact (PipelineHold.interval _ _ _ _ _ _ _ L U Y p Q)|].
   exact (StqFastTypeQBHeldMaskAlu.survives init env s j n u k p L N U Y Fr B P Q Un). }
 pose proof (recover _ _ _ _ _ _ _ L K N U T Fr Liv Pen I O M D) as W.
 destruct (span init env s j n u k L K N U T Fr Liv Pen I O M W) as [Un Z].
 destruct (Z Power) as [J A].
 split;[split;[lia|exact (conj U (conj E (conj X (conj Fr Un))))]|].
 split;[|exact A]. split;[exact N|]. split;[exact (window _ _ _ _ _ L ltac:(lia) J)|].
 intro Zero;rewrite Zero,Z.bits_0 in A;discriminate.
Qed.
Definition hit st v u := StqDataMerge.hit st v (StqFastGate.feed (NpcDeepLdIqAluFeed.line u))=true \/
 (u=O /\ StqDataMerge.hit st v (StqFastGate.feed 24)=true).
Lemma launch init env s j u v :
 DutTrace.legal init env s j -> (0<j)%nat -> (u<6)%nat -> hit (fst(s j)) v u ->
 exists k n,(n<128)%nat /\ origin s j n u k /\ StqFastTypeQBHeldLong.start s j n u k /\
   StqFastTypeQBHeldDest.dest (fst(s k)) u=v.
Proof.
 intros L J U [H|[-> H]].
 - destruct (NpcDeepLdIqAluFeed.prior _ _ _ j u v L J U H) as (k&n&N&Y&D).
   exists k,n. split;[exact N|]. split;[now left|]. split;[|exact D].
   destruct Y as (P&F&X&_&_&R). exact (conj P (conj F (conj X R))).
 - destruct (Frame.at_edge _ _ _ _ L) as [d H0].
   pose proof (CsrNormalSlotGate.live _ _ H0 (StqFastGate.grant24 _ _ _ H0 H)) as V.
   destruct (CsrPathRowCsr.past_issue _ _ _ _ L ltac:(lia) V) as [P [B Y]].
   pose proof (proj2 (CsrPathDstSlot.past _ _ _ _ L ltac:(lia) V)) as D.
   pose proof (CsrPathSerialLive.recent _ _ _ _ L V) as R.
   set (q:=last_load s j) in *.
   destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ q L ltac:(lia))) as [e Z].
   pose proof (eq_trans (eq_sym (CsrNormalIssue.accepted _ _ Z)) B) as E.
   set (n:=Z.to_nat (CsrPathRowIssue.tag (fst(s q)) O)).
   assert (Bound:0<=CsrPathRowIssue.tag (fst(s q)) O<128) by exact (bitSlice_bounds 19 26 _).
   exists q,n. split;[unfold n;lia|]. split;[right;auto|]. split.
   + split;[exact P|]. split;[exact (proj1 (proj1 (andb_true_iff _ _) E))|].
     split;[unfold n;lia|intros p T;exact (proj2 (proj2 (R p T)))].
   + exact (eq_trans (eq_sym D) (proj1 (Z.eqb_eq _ _) (proj2 (andb_prop _ _ H)))).
Qed.
Theorem owner init env s j u v :
 DutTrace.legal init env s j -> covers env s j -> (0<j)%nat -> (u<6)%nat ->
 hit (fst(s j)) v u ->
 DutTrace.signal (env j) reset_n_id 1 1 -> v<>0 ->
 exists n k,emission s j n k u /\ StqFastTypeQBWakeStart.owner s j v n.
Proof.
 intros L C J U H R NZ.
 destruct (launch _ _ _ j u v L J U H) as (k&n&N&Y&T0&D).
 destruct (resident _ _ _ _ _ _ _ L C N U Y T0
  (power _ _ _ _ L (WbRobCommit.running _ _ _ _ L R))) as [M [B W]].
 assert (T:recorded_tag (fst(s j)) n=v).
 { rewrite <-D. exact (StqFastTypeQBHeldDest.owner _ _ _ _ _ _ _ L N M (proj2 (proj2 (proj2 T0)))). }
 exists n,k. split;[exact M|]. split;[|exact W].
 split;[split;[exact B|congruence]|exact T].
Qed.
End NpcDeepLdIqAluResident.
