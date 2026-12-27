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
From Huma Require Import HumaDutCsrPathStep HumaDutGrant HumaDutCsrNormalBuffer HumaDutCsrNormalHistory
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
From Huma Require Import HumaDutCsrNormalSlotFields HumaDutPrfBank HumaDutPrfPort HumaDutStqDataProducer HumaDutArbResults HumaDutReadBank.
Import CsrNormalSlotFields Bus.
Local Open Scope Z_scope.
From Huma Require Import HumaDutCsrPathPrf HumaDutCsrPathForward HumaDutCsrNormalSlotGate
 HumaDutCsrNormalRequest HumaDutCsrNormalSlotMux HumaDutStqDataTag HumaDutStqDataForward
 HumaDutStqDataMerge HumaDutStqDataLive HumaDutStqDataWitness HumaDutStqDataMatchTag HumaDutStqDataResolve.
Import Bus CsrNormalSlotHistory.
Local Open Scope Z_scope.
Module CsrPathProducer.
Import CsrNormalSlotGate CsrNormalSlotMux.
Lemma running start env s k :
 DutTrace.legal start env s k -> k<>O -> occupied (fst (s k))=true ->
 flag (env (last_load s k)) 2=true.
Proof.
 induction k as [|j IH];[intros L N;contradiction|].
 intros L N V. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (DutEdge.at_edge _ _ _ _ L) as [a [J U]].
 destruct (DutInput.at_edge _ _ _ _ P) as [d [H [I D]]].
 pose proof (Seip.input_bit d _ (env j) 2 1 ltac:(vm_compute;reflexivity) I D) as R.
 destruct (CsrNormalSlotGate.next d _ H a _ _ J U R V) as (E&O&_).
 cbn [last_load]. destruct (load (fst (s j))) eqn:W;[exact E|].
 apply (IH P);[intro Y;subst j;rewrite (CsrPathStep.first _ _ _ P) in E;discriminate|].
 destruct O as [O|O];[discriminate O|exact O].
Qed.
Lemma issued start env s k a :
 DutTrace.legal start env s (S k) -> PhysicalGuard.active (fst (s (S k))) ->
 CsrReadonly.write (fst (s k)) a=true ->
 DutTrace.signal (env (cycle s k)) reset_n_id 1 1.
Proof.
 intros L A W.
 pose proof (proj1 (CsrNormalSlotHistory.trace _ _ _ _ a L A W)) as Z.
 destruct (CsrNormalRequest.trace _ _ _ _ _ L A W) as (J&F&_).
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H _]].
 unfold CsrReadonly.write in W. rewrite (BankRead.grant_value _ _ H) in W.
 rewrite !andb_true_iff in W. destruct W as [[_ V] _].
 pose proof (StqDataTag.prefix _ _ _ _ (CsrNormalHistory.last s k) L ltac:(lia)) as K.
 destruct (Frame.at_edge _ _ _ _ K) as [p T].
 pose proof (nonzero _ _ _ _ (DutEdge.previous _ _ _ _ L) ltac:(lia) V) as N.
 pose proof (running _ _ _ _ K N (live _ _ T F)) as E.
 refine (StqDataResolve.reset start env s (cycle s k) _ E).
 apply (StqDataTag.prefix _ _ _ _ _ L).
 lia.
Qed.
Definition result (s:nat->IFF) h :=
 let t:=fst (s h) in let a:=CsrPathPrf.tag t in
 if CsrPathPrf.skip t then 0 else StqDataProducer.from_sources t a (ArbReplay.replay s a h).
Lemma trace start env s h :
 DutTrace.legal start env s (S h) -> DutTrace.signal (env h) reset_n_id 1 1 ->
 CsrNormalIssue.operand (fst (s h))=result s h.
Proof.
 intros L R. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (DutInput.at_edge _ _ _ _ P) as [d [H [A B]]].
 set (st:=fst (s h)) in *.
 assert (U:routed d st).
 { intros k p n T. unfold input_at in T.
   destruct (row_at inputs p n) as [[m w b r e]|] eqn:E;[|contradiction].
   destruct r;[contradiction|]. change (m=k) in T. subst k.
   destruct (B _ _ _ E) as [v [_ X]]. eexists. exact (eq_trans (A _ _ _ E) X). }
 rewrite (CsrPathPrf.operand _ _ H U).
 unfold CsrPathPrf.source,result. fold st.
 rewrite (CsrPathForward.selected _ _ H),(CsrPathForward.value _ _ H).
 destruct (CsrPathPrf.skip st) eqn:O;[reflexivity|].
 set (a:=CsrPathPrf.tag st) in *.
 assert (V:0<=a<128) by exact (proj1 (CsrPathPrf.slice d st H 151 7 ltac:(lia) ltac:(lia) ltac:(lia))).
 unfold CsrPathPrf.skip in O. apply orb_false_iff in O as [_ O]. apply Z.eqb_neq in O. fold a in O.
 rewrite <- (StqDataProducer.history _ _ _ _ a L ltac:(lia)),(StqDataProducer.edge _ _ _ _ a L R V).
 symmetry. exact (StqDataProducer.forward_value st a).
Qed.
End CsrPathProducer.
