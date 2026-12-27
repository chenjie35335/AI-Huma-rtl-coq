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
 HumaDutExMulWinner HumaDutExMulResult HumaDutExMulCapture HumaDutCapture HumaDutStqWrite HumaDutArbKill HumaDutCsrIrq HumaDutExDiv HumaDutExDivWin HumaDutExMul HumaDutStqFastTypeQBHeldData HumaDutStqFastTypeQBHeldEnable HumaDutStqFastGate HumaDutStqFastTypeQBFwdRoute HumaDutStqDataPath HumaDutStqDataMerge HumaDutStqDataTag.
Module StqFastTypeQBHeldWalk.
Import ExMulMask ExMulCapture ExMulDispatch StatusBits.

Import StqFastTypeQBHeldData StqFastTypeQBHeldEnable StqFastTypeQBFwdRoute StqFastGate.
Definition opcode st i c :=
 match i with
 |25%nat=>mode st 236560 c
 |22%nat=>mode st 236734 c
 |20%nat=>mode st 236792 c
 |18%nat=>mode st 236850 c
 | _=>False end.
Definition available st after i :=
 match i with
 |25%nat=>flag st 52756=false /\ permitted after ExAluDispatch0.port
 |22%nat=>flag st 52813=false /\ permitted after ExAluDispatch1.port
 |20%nat=>flag st 52849=false /\ permitted after ExAluDispatch2.port
 |18%nat=>flag st 52886=false /\ permitted after ExAluDispatch3.port
 | _=>False end.
Definition schedule (s:nat->IFF) k t i :=
 exists q,(k<=q<t)%nat /\ priority (fst(s q)) i /\
 ((k<q)%nat -> exists c,opcode (fst(s k)) i c) /\
 (forall p,(k<=p<q)%nat ->
   ~priority (fst(s p)) i /\ available (fst(s p)) (fst(s(S p))) i).
Lemma keep st after i a c :
 PrfEdge.timing st after -> forall d, observed d after -> Bus.routed d after ->
 opcode st i c -> ~priority st i -> available st after i ->
 StqDataMerge.hit st a (feed i)=true -> opcode after i c /\ same st after i a.
Proof.
 intros T d J I C N U G.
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
 { destruct U as [F P]. assert (W:flag st 56890=true).
   { change (flag st 56890<>false) in N. destruct (flag st 56890);congruence. }
   exact (retry3 _ _ _ _ T d J I F P W C G). }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { destruct U as [F P]. assert (W:flag st 56756=true).
   { change (flag st 56756<>false) in N. destruct (flag st 56756);congruence. }
   exact (retry2 _ _ _ _ T d J I F P W C G). }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { destruct U as [F P]. assert (W:flag st 56811=true).
   { change (flag st 56811<>false) in N. destruct (flag st 56811);congruence. }
   exact (retry1 _ _ _ _ T d J I F P W C G). }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { destruct U as [F P]. assert (W:flag st 56672=true).
   { change (flag st 56672<>false) in N. destruct (flag st 56672);congruence. }
   exact (retry0 _ _ _ _ T d J I F P W C G). }

 destruct i;contradiction.
Qed.
Theorem walk init env s k t i a : DutTrace.legal init env s t ->
 (forall p,(k<=p<t)%nat -> DutTrace.signal (env p) reset_n_id 1 1) ->
 schedule s k t i -> StqDataMerge.hit (fst(s k)) a (feed i)=true ->
 exists q,(k<=q<t)%nat /\ priority (fst(s q)) i /\ same (fst(s k)) (fst(s q)) i a.
Proof.
 intros L R (q&M&P&C&A) G. exists q. split;[exact M|]. split;[exact P|].
 destruct (Nat.eq_dec k q) as [<-|N];[exact (conj G eq_refl)|].
 destruct (C ltac:(lia)) as [c D].
 assert (Path:forall n,(k<=n<=q)%nat ->
   opcode (fst(s n)) i c /\ same (fst(s k)) (fst(s n)) i a).
 { intros n [Z B0]. induction Z as [|n H IH].
   - exact (conj D (conj G eq_refl)).
   - destruct (IH ltac:(lia)) as [B [V W]]. destruct (A n ltac:(lia)) as [Y U].
     pose proof (StqDataTag.prefix _ _ _ _ (S n) L ltac:(lia)) as Q.
     destruct (PrfEdge.running _ _ _ _ (StqDataTag.prefix _ _ _ _ (S (S n)) L ltac:(lia)) (R (S n) ltac:(lia))) as (d & _ & J & I & _).
     destruct (keep _ _ _ _ _ (PrfEdge.running _ _ _ _ Q (R n ltac:(lia))) d J I B Y U V) as [K [E X]].
     exact (conj K (conj E (eq_trans X W))). }
 exact (proj2 (Path q ltac:(lia))).
Qed.
End StqFastTypeQBHeldWalk.
