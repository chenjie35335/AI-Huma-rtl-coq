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
 HumaDutExMulWinner HumaDutExMulResult HumaDutExMulCapture HumaDutCapture HumaDutStqWrite HumaDutArbKill HumaDutCsrIrq HumaDutExDiv HumaDutExDivWin HumaDutExMul HumaDutStqFastTypeQBHeldWalk HumaDutStqFastTypeQBHeldTime HumaDutStqFastTypeQBHeldData HumaDutStqFastTypeQBHeldEnable HumaDutStqFastTypeQBFwdRoute HumaDutStqFastGate HumaDutStqDataMerge HumaDutStqDataTag HumaDutStqFastTypeQBHeldBlock0 HumaDutStqFastTypeQBHeldBlock1 HumaDutStqFastTypeQBHeldBlock2 HumaDutStqFastTypeQBHeldBlock3.
Module StqFastTypeQBHeldLocked.
Import ExMulMask ExMulCapture ExMulDispatch StatusBits.

Import StqFastTypeQBHeldWalk StqFastTypeQBFwdRoute StqFastTypeQBHeldTime StqFastGate.
Definition carried st i :=
 match i with
 |25%nat=>flag st 236994=true -> flag st (id (ExAluEnable.overlap ExAluDispatch0.port))=false
 |22%nat=>flag st 236994=true -> flag st (id (ExAluEnable.overlap ExAluDispatch1.port))=false
 |20%nat=>flag st 236994=true -> flag st (id (ExAluEnable.overlap ExAluDispatch2.port))=false
 |18%nat=>flag st 236994=true -> flag st (id (ExAluEnable.overlap ExAluDispatch3.port))=false
 | _=>False end.
Lemma guarded d st after i a :
 observed d st -> flag after 89879=false -> ~priority st i -> carried after i ->
 StqDataMerge.hit st a (feed i)=true -> available st after i.
Proof.
 intros H F N U G.
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { assert (W:flag st 56890=true).
   { change (flag st 56890<>false) in N. destruct (flag st 56890);congruence. }
   exact (conj (StqFastTypeQBHeldBlock3.no_issue _ _ H (grant18 _ _ _ H G) W) (conj F U)). }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { assert (W:flag st 56756=true).
   { change (flag st 56756<>false) in N. destruct (flag st 56756);congruence. }
   exact (conj (StqFastTypeQBHeldBlock2.no_issue _ _ H (grant20 _ _ _ H G) W) (conj F U)). }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { assert (W:flag st 56811=true).
   { change (flag st 56811<>false) in N. destruct (flag st 56811);congruence. }
   exact (conj (StqFastTypeQBHeldBlock1.no_issue _ _ H (grant22 _ _ _ H G) W) (conj F U)). }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { assert (W:flag st 56672=true).
   { change (flag st 56672<>false) in N. destruct (flag st 56672);congruence. }
   exact (conj (StqFastTypeQBHeldBlock0.no_issue _ _ H (grant25 _ _ _ H G) W) (conj F U)). }

 destruct i;contradiction.
Qed.
Lemma decide st i : {priority st i}+{~priority st i}.
Proof.
 do 27 (destruct i as [|i];[cbn [priority];first [left;exact I|right;intro V;exact V|apply Bool.bool_dec]|]).
 right;intro V;exact V.
Qed.
Lemma earliest (s:nat->IFF) k q i : (k<=q)%nat ->
 (exists p,(k<=p<=q)%nat /\ priority (fst(s p)) i /\
  forall m,(k<=m<p)%nat -> ~priority (fst(s m)) i) \/
 (forall p,(k<=p<=q)%nat -> ~priority (fst(s p)) i).
Proof.
 induction q as [|q IH]; intro N.
 - destruct (decide (fst(s O)) i) as [V|V].
   + left. exists O. split;[lia|]. split;[exact V|intros;lia].
   + right. intros p P. replace p with O by lia. exact V.
 - destruct (Nat.eq_dec k (S q)) as [->|K].
   + destruct (decide (fst(s(S q))) i) as [V|V].
     * left. exists (S q). split;[lia|]. split;[exact V|intros;lia].
     * right. intros p P. replace p with (S q) by lia. exact V.
   + destruct (IH ltac:(lia)) as [(p&P&V&B)|A].
     * left. exists p. split;[lia|]. auto.
     * destruct (decide (fst(s(S q))) i) as [V|V].
       -- left. exists (S q). split;[lia|]. split;[exact V|intros;apply A;lia].
       -- right. intros p P. destruct (Nat.eq_dec p (S q)) as [->|D];[exact V|apply A;lia].
Qed.
Theorem march init env s k t i a q :
 DutTrace.legal init env s t -> ready env s k t ->
 (k<=q<t)%nat -> priority (fst(s q)) i ->
 ((k<q)%nat -> exists c,opcode (fst(s k)) i c) ->
 (forall p,(k<=p<q)%nat -> ~priority (fst(s p)) i ->
    StqDataMerge.hit (fst(s p)) a (feed i)=true -> carried (fst(s(S p))) i) ->
 StqDataMerge.hit (fst(s k)) a (feed i)=true -> schedule s k t i.
Proof.
 intros L R M P C A G.
 destruct (earliest s k q i ltac:(lia)) as [(r&U&V&B)|X];[|contradiction (X q ltac:(lia) P)].
 exists r. split;[lia|]. split;[exact V|]. split;[intros;apply C;lia|].
 intros p [K Y]. split;[apply B;lia|]. destruct (C ltac:(lia)) as [c D].
 assert (Path:forall n,(k<=n<=p)%nat ->
  opcode (fst(s n)) i c /\ StqDataMerge.hit (fst(s n)) a (feed i)=true).
 { intros n [T Z]. induction T as [|n E IH].
   - exact (conj D G).
   - destruct (IH ltac:(lia)) as [O H]. pose proof (B n ltac:(lia)) as N.
     pose proof (proj2 (R (S n) ltac:(lia))) as F.
     pose proof (StqDataTag.prefix _ _ _ _ (S n) L ltac:(lia)) as Q.
     destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ Q)) as [d J].
     pose proof (guarded d _ _ _ _ J F N (A n ltac:(lia) N H) H) as X.
     destruct (PrfEdge.running _ _ _ _ (StqDataTag.prefix _ _ _ _ (S (S n)) L ltac:(lia))
       (proj1 (R (S n) ltac:(lia)))) as (d' & _ & J' & I' & _).
     destruct (keep _ _ _ _ _ (PrfEdge.running _ _ _ _ Q (proj1 (R n ltac:(lia)))) d' J' I' O N X H)
       as [O' [H' _]]. exact (conj O' H'). }
 pose proof (proj2 (Path p ltac:(lia))) as H. pose proof (B p ltac:(lia)) as N.
 destruct (Frame.at_edge _ _ _ _ (StqDataTag.prefix _ _ _ _ p L ltac:(lia))) as [d J].
 exact (guarded _ _ _ _ _ J (proj2 (R (S p) ltac:(lia))) N (A p ltac:(lia) N H) H).
Qed.
End StqFastTypeQBHeldLocked.
