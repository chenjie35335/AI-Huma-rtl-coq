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
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrEvent
  HumaDutCsrSlots0 HumaDutCsrExact HumaDutCsrAlias HumaDutCsrReadonly
  HumaDutCsrWrite HumaDutCsrIrq HumaDutCsrStep HumaDutEdge.
Import CsrRoute PhysicalEvent.
From Huma Require Import HumaDutCsr HumaDutCsrCommands HumaDutLoadCore HumaDutLoadDecode
  HumaDutCsrSlots1 HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4.
Import LoadLogic CsrCommands.
From Huma Require Import HumaDutBankRef HumaDutBankPins HumaDutEdgeRetire.
Import BankRef BankPins CsrWrite.
From Huma Require Import HumaDutBankDut HumaDutCsrPrecise HumaCsrBank HumaCsr.
Import PhysicalCsr.
Local Open Scope Z_scope.
From Huma Require Import HumaDutBankStep HumaDutCsrRead HumaDutCsrPins HumaDutLoadHistory
  HumaDutLoadFetch HumaDutRobFlags HumaDutReadRoute.
From Huma Require HumaEmbed.
From Huma Require Import HumaDutBankRead HumaDutTrapLogic HumaDutTrapAgreement HumaDutTrapPriority
  HumaDutTrapCases HumaDutLdEnable HumaDutInterrupt HumaDutRetire.
From Huma Require Import HumaDutPc HumaDutInput HumaDutSeqDecode.
From Huma Require Import HumaDutModeDut.
Import ModeDut.
From Huma Require Import HumaDutModeTrace.
From Huma Require Import HumaDutStatusBits HumaDutStatusData HumaDutStatusGate.
From Huma Require Import HumaDutArbMerge HumaDutWbBase.
From Huma Require Import HumaDutTrapNext HumaDutCsrNormalInject.
From Huma Require Import HumaCsrChecker HumaDutIrqEnabled.
From Huma Require Import HumaDutTrapNextWrite.
From Huma Require Import HumaDutIrqPack HumaDutIrqDeleg HumaDutIrqCapture HumaDutIrqCandidates.
From Huma Require Import HumaDutTrapNextReplay.
From Huma Require Import HumaDutTrapNextIrq HumaDutCsrNormalPort HumaDutSeip.
From Huma Require Import HumaDutIrqBits HumaDutReadZero.
From Huma Require Import HumaDutGrant HumaDutCsrNormalBuffer HumaDutCsrNormalHistory
 HumaDutCsrNormalReadDut HumaDutCsrNormalData LatestVisibleWrite.

From Huma Require Import HumaDutCsrNormalAlias HumaDutCsrNormalMasks HumaDutCsrNormalAligned HumaDutCsrNormalBitMatch HumaDutCsrNormalTrim HumaDutCsrNormalImmediate HumaDutCsrNormalOrigin HumaDutCsrPathCommand.
Import StatusBits IrqPack CsrNormalData CsrNormalAlias.
Local Open Scope Z_scope.

From Huma Require Import HumaDutPriority HumaDutStoreRetirement HumaDutChecker.
From Huma Require Import HumaDutCsrPathReg HumaDutRead HumaDutRs1Rows
 HumaDutReadLanes HumaDutCapture HumaDutCapture0 HumaDutSlotsBank0 HumaDutFetchLine
 HumaDutStqDataVersion HumaDutArbReplay HumaDutCsrNormalSlotHistory HumaDutCsrNormalIssue
 HumaDutMatchRead.
Import Bus.
Local Open Scope Z_scope.
From Huma Require Import HumaDutCsrPathRs1 HumaDutCsrNormalSlotFields HumaDutPrfBank HumaDutPrfPort HumaDutStqDataProducer HumaDutArbResults HumaDutReadBank.
Import CsrNormalSlotFields Bus.
Local Open Scope Z_scope.
From Huma Require Import HumaDutCsrPathPrf HumaDutCsrPathForward HumaDutCsrNormalSlotGate
 HumaDutCsrNormalRequest HumaDutCsrNormalSlotMux HumaDutStqDataTag HumaDutStqDataForward
 HumaDutStqDataMerge HumaDutStqDataLive HumaDutStqDataWitness HumaDutStqDataMatchTag HumaDutStqDataResolve.
Import Bus CsrNormalSlotHistory.
Local Open Scope Z_scope.
From Huma Require Import HumaDutCsrPathProducer.
From Huma Require Import HumaDutCsrPathSource HumaDutCsrPathCommit HumaDutCsrPathTerminal
 HumaDutCsrNormalReadResult HumaDutCsrNormalMisaPolicy HumaDutRobDoneSpan HumaDutCsrNormalMisaLink.
Import CsrPathSource CsrPathCommand CsrNormalAligned CsrNormalReadResult.
From Huma Require Import HumaDutCsrPathPacket HumaDutCsrPathField HumaDutCsrNormalRead
 HumaDutCsrNormalReadBits HumaDutCsrNormalReadLink HumaDutCsrNormalMasked HumaDutCsrNormalLink
 HumaDutCsrNormalExecute HumaDutCsrNormalBank HumaDutCsrNormalPins HumaDutCsrNormalFinal.
Import Bus.
Local Open Scope Z_scope.
From Huma Require Import HumaDutCsrPathRoute HumaDutCsrPathZicsr.
Import CsrPathRoute CsrNormalReadBits.
Local Open Scope Z_scope.

From Huma Require Import HumaDutCsrPathBank HumaDutCsrPathWindow HumaDutCsrPathRequest HumaDutCsrPathHead HumaDutCsrPathDenied HumaDutTransactions.
Module CsrPathLink.
Import CsrPathRequest CsrPathWindow.
(* The issue-window obligations speak only about retirement metadata, the
   decoded IQ packet and source tags. Buffer validity, port strobes and the
   reference CSR-enable vector are consequences, including for rs1=x0. *)
Definition src (s:nat->IFF) h := fst (s (last_load s h)).
Definition fields t x :=
 CsrNormalIssue.cmd t=LoadHistory.funct3 x /\
 CsrNormalIssue.imm t=bitSlice x 15 20 /\
 CsrNormalIssue.immediate t=(4<=?LoadHistory.funct3 x) /\
 CsrNormalIssue.address t=bitSlice x 20 32.
(* A read-only CSR may leave a live FU cycle in an earlier epoch. Only
   an actual buffered write or a slot since the last flush is relevant. *)
Definition unflushed (s:nat->IFF) h k :=
 forall q,(h<q<k)%nat -> flag (fst(s q)) 89879=false.
Definition relevant s h k :=
 live s h k /\ ((h=CsrNormalHistory.last s k /\ CsrNormalBuffer.issue (fst(s h))=true) \/
                unflushed s h k).
Definition complete s k old i x :=
 candidate x=true -> write x=true -> RobFlags.kind old i=7 /\ exists h, live s h k /\ unflushed s h k.
Definition sound s k old i x :=
 RobFlags.kind old i=7 -> forall h, relevant s h k ->
 candidate x=true /\ CsrNormalIssue.rob (src s h)=MatchRead.robid old i /\ fields (src s h) x.
Definition policy s k old i x :=
 write x=true -> candidate x=true -> covered (bitSlice x 20 32) ->
 ((4<=?LoadHistory.funct3 x)=false ->
  coherent s (cycle s k) (CsrPathRs1.version old k i x)) /\
 (CsrNormalImmediate.command x<>1 -> CsrPathPacket.width s k).
Definition consistent s k old st i :=
 let x:=instruction s k old i in
 if LdEnable.trap old then
   LoadDecode.accepted st=true -> legal old x=true -> write x=false
 else complete s k old i x /\ sound s k old i x /\ policy s k old i x.
Lemma issue start env s k h x :
 DutTrace.legal start env s k -> live s h k -> fields (src s h) x ->
 CsrNormalBuffer.issue (fst (s h))=write x.
Proof.
 intros L (J&F&W) (D&Z0&_).
 pose proof (StqDataTag.prefix _ _ _ _ (S h) L ltac:(lia)) as P.
 destruct (CsrNormalSlotHistory.step _ _ _ _ P) as (d & u & b & H & _ & _ & R & N).
 assert (B:b=true).
 { specialize (W h ltac:(lia)).
   unfold keep in W. apply andb_true_iff in W as [V _].
   unfold flag,word in V. rewrite (proj2 (Retire.reset_path d _ b H R)) in V.
   destruct b;[reflexivity|discriminate]. }
 destruct (CsrNormalSlotHistory.past _ _ _ _ (DutEdge.previous _ _ _ _ P)
  (N B) (CsrNormalSlotGate.live _ _ H F)) as (_&_&Q&_&U&_).
 rewrite (CsrNormalRequest.enable _ _ H),F. unfold CsrNormalBuffer.func.
 rewrite Q,U. unfold CsrNormalIssue.cmd,CsrNormalIssue.imm,src in D,Z0.
 now rewrite D,Z0.
Qed.
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (k:nat).
Let old:=fst (s k).
Let st:=fst (s (S k)).
Let i:=Slots.slot (env (S k)).
Let x:=instruction s k old i.
Hypothesis L:DutTrace.legal start env s (S k).
Hypothesis E:Priority.event (env k) (env (S k)) old i.
Hypothesis C:CsrIrq.arbitration old st.
Hypothesis M:CsrIrq.taken old=false -> PhysicalChecker.matching old st i.
Let A:=StoreRetirement.active _ _ _ _ L E.
Lemma observed_request : LdEnable.trap old=false -> request st=candidate x && write x.
Proof.
 intro N. destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 destruct (CsrPathDenied.normal d st H old A C N) as [F B].
 pose proof (LoadFetch.fetch _ _ _ _ L A) as Y. fold st i in Y.
 pose proof (CsrPathRequest.retired _ _ _ _ L A C M F) as R0. fold old st i x in R0. rewrite F,R0 in Y.
 destruct (candidate x && write x) eqn:W.
 - apply andb_true_iff in W as [K T]. apply code in K.
   unfold request. rewrite F. cbn [andb].
   rewrite <-Y in K,T. exact (CsrPathDenied.fault _ _ H A F K T B).
 - pose proof (CsrPathRequest.trace _ _ _ _ L A C M) as R. fold st old i x in R.
   rewrite R,F. unfold legal. destruct (candidate x),(write x);try discriminate;now rewrite ?andb_false_r.
Qed.
Lemma live_grant : grant old i=true ->
 RobFlags.kind old i=7 /\ LdEnable.trap old=false /\
 live s (CsrNormalHistory.last s k) k /\ CsrNormalBuffer.issue (CsrNormalHistory.packet s k)=true.
Proof.
 intro G. pose proof (CsrPathHead.grant _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L)) E) as Gr. fold old in Gr. rewrite Gr in G.
 rewrite !andb_true_iff,Z.eqb_eq,negb_true_iff in G. destruct G as [[K T] V].
 exact (conj K (conj T (latest _ _ _ _ (DutEdge.previous _ _ _ _ L)
   (CsrPathCommit.positive _ _ _ _ L E) V))).
Qed.
Lemma align : consistent s k old st i -> request st=grant old i.
Proof.
 unfold consistent. fold x. intro R. destruct (LdEnable.trap old) eqn:N.
 - pose proof (CsrPathRequest.trace _ _ _ _ L A C M) as T. fold st old i x in T.
   rewrite T. destruct (grant old i) eqn:G.
   + destruct (live_grant G) as (_&U&_). congruence.
   + destruct (LoadDecode.accepted st),(legal old x);try reflexivity;exact (R eq_refl eq_refl).
 - rewrite (observed_request N). destruct R as (D&Q&_).
   destruct (grant old i) eqn:G.
   + destruct (live_grant G) as (K&_&B&Y). destruct (Q K _ (conj B (or_introl (conj eq_refl Y)))) as (P&_&Z0).
     pose proof (issue _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) B Z0) as W.
     unfold CsrNormalHistory.packet in Y. now rewrite P,<- W,Y.
   + destruct (candidate x && write x) eqn:V;[|reflexivity].
     apply andb_true_iff in V as [P W]. destruct (D P W) as [K [h [B H0]]].
     destruct (Q K h (conj B (or_intror H0))) as (_&_&Z0).
     pose proof (DutEdge.previous _ _ _ _ L) as U.
     pose proof (persist _ _ _ _ _ U B (eq_trans (issue _ _ _ _ _ _ U B Z0) W)) as J.
     pose proof (CsrPathHead.grant _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L)) E) as Gr. fold old in Gr. rewrite Gr in G.
     fold old in G,J. rewrite K,N,J in G. discriminate.
Qed.
Theorem ready : consistent s k old st i -> CsrPathRoute.ready s k old st i.
Proof.
 intro R. pose proof (align R) as J. split;[exact J|]. intro G.
 destruct (live_grant G) as (K&N&B&Y).
 unfold consistent in R. rewrite N in R. fold x in R. destruct R as (_&Q&P).
 destruct (Q K _ (conj B (or_introl (conj eq_refl Y)))) as (T&Tag&Z0).
 pose proof (issue _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) B Z0) as W.
 unfold CsrNormalHistory.packet in Y. rewrite Y in W.
 destruct Z0 as (D&U&I&Addr).
 split;[exact Addr|]. intro Covered. rewrite G in J.
 pose proof (CsrPathRoute.reference _ _ _ _ L E C M J) as Refer. fold st old i in Refer. rewrite Refer in Covered.
 destruct (P (eq_sym W) T Covered) as [V F]. split.
 - split;[exact Tag|]. right. change (CsrNormalIssue.rob (CsrNormalSlotHistory.source s k)=MatchRead.robid old i) in Tag.
   rewrite Tag. fold x. split;[exact D|]. split;[exact I|].
   change (if 4<=?LoadHistory.funct3 x then CsrNormalIssue.imm (src s (CsrNormalHistory.last s k))=bitSlice x 15 20
     else coherent s (cycle s k) (CsrPathRs1.version old k i x)).
   destruct (4<=?LoadHistory.funct3 x) eqn:S;[exact U|exact (V eq_refl)].
 - apply andb_true_iff in J as [Acc Code].
   destruct (Frame.at_edge _ _ _ _ L) as [d H].
   pose proof (LoadFetch.fetch _ _ _ _ L A) as X. fold st i in X.
   pose proof (CsrPathRequest.retired _ _ _ _ L A C M Acc) as R0. fold old st i x in R0. rewrite Acc,R0 in X.
   rewrite (proj1 (CsrNormalImmediate.decoded d st x H A Acc X Code)). exact F.
Qed.
End Trace.

Definition allowed s k old st i:=
 consistent s k old st i /\
 (grant old i=true -> CsrPathBank.epc old (word old 235494)).
Definition requirement (env:nat->State) s k old st i n f :=
 if Nat.eq_dec n 37 then consistent s k old st i /\ CsrPathCommit.required env s k i
 else match BankPins.lookup n with
 | Some c =>
   if CsrNormalBank.shared n then consistent s k old st i
   else (Transactions.possible st i \/ Transactions.drives_csr old st i=true) ->
     CsrNormalMisaLink.bank s k old st i n c
 | None =>
   match CsrNormalPins.lookup n,LdEnable.trap old with
   | Some _,false => allowed s k old st i
   | _,_ => CsrNormalMisaLink.requirement s k (env k) old st i n f
   end
 end.
Theorem reduce start env s k :
 DutTrace.legal start env s (S k) ->
 let old:=fst (s k) in let st:=fst (s (S k)) in let i:=Slots.slot (env (S k)) in
 Priority.event (env k) (env (S k)) old i -> CsrIrq.arbitration old st ->
 (CsrIrq.taken old=false -> PhysicalChecker.matching old st i) ->
 forall n f, requirement env s k old st i n f -> CsrPathBank.previous env s k old st i n f.

Proof.
 intros L old st i E C M n f R. apply (CsrPathBank.reduce _ _ _ _ L E C M n f).
 fold old st i. pose proof (ready _ _ _ _ L E C M) as U. fold old st i in U.
 unfold requirement in R. unfold CsrPathBank.requirement.
 destruct (Nat.eq_dec n 37);[exact (conj (U (proj1 R)) (proj2 R))|].
 destruct (BankPins.lookup n) as [c|].
 - destruct (CsrNormalBank.shared n);[exact (U R)|exact R].
 - destruct (CsrNormalPins.lookup n) as [c|];[|exact R].
   destruct (LdEnable.trap old);[exact R|exact (conj (U (proj1 R)) (proj2 R))].
Qed.
End CsrPathLink.
