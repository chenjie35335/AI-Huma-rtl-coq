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

From Huma Require Import HumaDutCsrNormalAlias HumaDutCsrNormalMasks HumaDutCsrNormalAligned HumaDutCsrNormalBitMatch HumaDutCsrNormalTrim HumaDutCsrNormalImmediate HumaDutCsrNormalOrigin.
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
Module CsrPathSource.
Lemma limits d st : observed d st -> 0<=CsrNormalIssue.operand st<2^32.
Proof.
 intro H. unfold CsrNormalIssue.operand.
 exact (proj1 (PhysicalPc.get d st H 333944 32 650 789 ltac:(vm_compute;auto))).
Qed.
Lemma bound d st : observed d st -> 0<=CsrNormalData.arg st<2^32.
Proof.
 intro H. unfold CsrNormalData.arg.
 exact (proj1 (PhysicalPc.get d st H 215200 32 826 228 ltac:(vm_compute;auto))).
Qed.
(* PRF reads and registered bypasses require a live physical tag.
   Only a matching fast producer needs to supply its value. *)
Definition coherent (s:nat->IFF) h v :=
 let t:=fst (s h) in let a:=CsrPathPrf.tag t in
 if CsrPathPrf.skip t then snd v=0
 else if StqDataForward.fast t a then
  (StqDataForward.late t a=true -> StqDataMatchTag.same_tag s h a v) /\
  Forall (StqDataWitness.matches t a 32 (StqDataVersion.fetch s v)) live_producers
 else StqDataMatchTag.same_tag s h a v.
Lemma replay start env s h v :
 DutTrace.legal start env s h -> DutTrace.legal start env s (fst v) -> coherent s h v ->
 CsrPathProducer.result s h mod 2^32=StqDataVersion.fetch s v mod 2^32.
Proof.
 intros L T C. unfold coherent in C. unfold CsrPathProducer.result.
 set (t:=fst (s h)) in *. set (a:=CsrPathPrf.tag t) in *.
 destruct (CsrPathPrf.skip t).
 - unfold StqDataVersion.fetch. rewrite C. reflexivity.
 - destruct (StqDataForward.fast t a) eqn:F.
   + apply (StqDataWitness.combine s h a 32 (StqDataVersion.fetch s v) ltac:(lia)). split;[|exact (proj2 C)].
     intros [X|X];[change (StqDataForward.fast t a=false) in X;congruence|].
     now rewrite (StqDataMatchTag.replay _ _ _ _ _ _ L T (proj1 C X)).
   + unfold StqDataProducer.from_sources.
     now rewrite F,(StqDataMatchTag.replay _ _ _ _ _ _ L T C).
Qed.
Definition packet s k old i x :=
 let src:=CsrNormalSlotHistory.source s k in let f:=LoadHistory.funct3 x in
 CsrNormalIssue.cmd src=f /\ CsrNormalIssue.immediate src=(4<=?f) /\
 (if 4<=?f then CsrNormalIssue.imm src=CsrNormalImmediate.zimm x
  else coherent s (cycle s k) (CsrPathRs1.version old k i x)).
Definition linked s k old i :=
 let src:=CsrNormalSlotHistory.source s k in let id:=CsrNormalIssue.rob src in
 id=MatchRead.robid old i /\
 ((CsrNormalOrigin.intact s (cycle s k) k id /\
   packet s k old i (CsrNormalOrigin.allocation s (cycle s k) id)) \/
   packet s k old i (CsrNormalOrigin.allocation s k id)).
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (k:nat).
Let old:=fst (s k).
Let st:=fst (s (S k)).
Let i:=Slots.slot (env (S k)).
Let x:=LoadFetch.raw st i.
Let h:=cycle s k.
Let src:=fst (s h).
Hypothesis L:DutTrace.legal start env s (S k).
Hypothesis E:Priority.event (env k) (env (S k)) old i.
Hypothesis C:CsrIrq.arbitration old st.
Hypothesis M:CsrIrq.taken old=false -> PhysicalChecker.matching old st i.
Let A:=StoreRetirement.active _ _ _ _ L E.
Lemma issue a : CsrReadonly.write old a=true -> enabled st a=true ->
 (4<=?LoadHistory.funct3 x)=false -> coherent s h (CsrPathRs1.version old k i x) ->
 CsrNormalIssue.operand src=CsrNormalData.arg st.
Proof.
 intros U V F Y.
 pose proof (proj1 (CsrNormalSlotHistory.trace _ _ _ _ a L A U)) as D. fold h in D.
 pose proof (StqDataTag.prefix _ _ _ _ (S h) L ltac:(lia)) as P.
 pose proof (CsrPathProducer.trace _ _ _ _ P (CsrPathProducer.issued _ _ _ _ _ L A U)) as O. fold src in O.
 pose proof (CsrPathRs1.operand _ _ _ _ L E C M _ V F) as R. fold old st i x in R.
 assert (Q:(fst (CsrPathRs1.version old k i x)<=k)%nat).
 { unfold CsrPathRs1.version. cbv zeta. destruct (_ =? _);[apply Nat.le_refl|apply StqDataVersion.bounded]. }
 pose proof (replay start env s h (CsrPathRs1.version old k i x) (DutEdge.previous _ _ _ _ P)
   (StqDataTag.prefix _ _ _ _ (fst (CsrPathRs1.version old k i x)) L ltac:(lia)) Y) as K.
 rewrite <-O,<-R in K.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ P)) as [p G].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 fold src in G. pose proof (limits _ _ G) as X.
 fold st in H. pose proof (bound _ _ H) as B.
 exact (eq_trans (eq_sym (Z.mod_small _ _ X)) (eq_trans K (Z.mod_small _ _ B))).
Qed.
Theorem correspondence a : CsrReadonly.write old a=true -> enabled st a=true ->
 linked s k old i -> CsrNormalOrigin.correspondence s k old st i.
Proof.
 intros U V [Tag D]. split;[exact Tag|]. right.
 pose proof (CsrNormalOrigin.retired _ _ _ _ L A C M _ V) as R. fold st i old x in R. rewrite <-Tag in R.
 pose proof (proj1 (CsrNormalSlotHistory.trace _ _ _ _ a L A U)) as J.
 assert (P:packet s k old i x).
 { rewrite R. destruct D as [[I Q]|Q];[|exact Q].
   rewrite (CsrNormalOrigin.keep s (cycle s k) k _ ltac:(lia) I). exact Q. }
 rewrite <-R. destruct P as (G&F&Y). split;[exact G|]. split;[exact F|].
 destruct (4<=?LoadHistory.funct3 x) eqn:B;[exact Y|exact (issue a U V B Y)].
Qed.
End Trace.
End CsrPathSource.
