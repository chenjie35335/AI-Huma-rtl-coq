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

Module CsrPathWindow.
Import CsrNormalBuffer.
Definition keep t:=flag t PhysicalGuard.running && negb (CsrNormalBuffer.clear t).
Definition live (s:nat->IFF) h k:=(h<k)%nat /\ flag (fst (s h)) 52768=true /\
 forall j, (h<=j<k)%nat -> keep (fst (s j))=true.
Lemma step start env s j:
 DutTrace.legal start env s (S j) ->
 let old:=fst (s j) in let next:=fst (s (S j)) in
 valid next=keep old && (issue old || valid old).
Proof.
 intros L old next.
 destruct (CsrNormalSlotHistory.step _ _ _ _ L) as (d & d' & b & H & H' & U & R & N).
 fold old next in H,H',U,R.
 pose proof (Retire.reset_path d old b H R) as Y.
 assert (X:flag old PhysicalGuard.running=b).
 { unfold flag,word. rewrite (proj2 Y). destruct b;reflexivity. }

  pose proof (tap_bit _ _ H 53420 296 936 ltac:(vm_compute;auto)) as W.
  pose proof (tap_bit _ _ H 57258 306 231 ltac:(vm_compute;auto)) as C.
  pose proof (tap_bit _ _ H 235497 848 856 ltac:(vm_compute;auto)) as A.
  assert (P : good d old 1 (node 57259) (Z.b2z (issue old || valid old))).
  { split;[destruct (issue old || valid old);cbn;lia|].
    exact (gate_or d old H 57259 301 174 53420 235497 _ _ ltac:(vm_compute;reflexivity) W A). }
  assert (Z0:good d old 1 (RV.lit 1 0) 0) by (split;[lia|reflexivity]).
  pose proof (mux d old H 57260 309 19 1 57258 (RV.lit 1 0) (node 57259) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) C Z0 P) as T.
  pose proof (mux d old H 323817 315 312 1 2 (node 57260) (RV.lit 1 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) R T Z0) as D.
  unfold keep. rewrite X. unfold valid at 1. unfold flag at 1. rewrite (CsrNormalBuffer.sample d old H d' next 235497 1 323817 848 856 315 312 _ H' U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) D).

 unfold CsrNormalBuffer.clear. destruct b,(flag old 57258),(issue old),(valid old);reflexivity.
Qed.
Lemma persist start env s k h :
 DutTrace.legal start env s k -> live s h k -> issue (fst (s h))=true ->
 valid (fst (s k))=true.
Proof.
 induction k as [|j IH]; intros L (B&F&W) X;[lia|].
 rewrite (step _ _ _ _ L),(W j ltac:(lia)). apply orb_true_iff.
 destruct (Nat.eq_dec h j) as [->|N];[now left|].
 right. apply (IH (DutEdge.previous _ _ _ _ L));[|exact X].
 split;[lia|]. split;[exact F|]. intros n Y. apply W;lia.
Qed.
Lemma latest start env s k :
 DutTrace.legal start env s k -> k<>O -> valid (fst (s k))=true ->
 live s (CsrNormalHistory.last s k) k /\ issue (CsrNormalHistory.packet s k)=true.
Proof.
 induction k as [|j IH];intros L N V;[lia|].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 rewrite (step _ _ _ _ L) in V. apply andb_true_iff in V as [W V].
 unfold CsrNormalHistory.packet. cbn [CsrNormalHistory.last].
 destruct (issue (fst (s j))) eqn:X.
 - split;[|exact X]. split;[lia|]. split.
   + destruct (Frame.at_edge _ _ _ _ P) as [d H].
     rewrite (CsrNormalRequest.enable _ _ H) in X. apply andb_true_iff in X. exact (proj1 X).
   + intros n B. replace n with j by lia. exact W.
 - assert (J:j<>O).
   { destruct (CsrNormalSlotHistory.step _ _ _ _ L) as (d & a & b & H & _ & _ & R & B).
     apply B. apply andb_true_iff in W as [Y _]. unfold flag,word in Y.
     rewrite (proj2 (Retire.reset_path d _ b H R)) in Y. destruct b;[reflexivity|discriminate]. }
   destruct (IH P J V) as ((B&F&T)&Y). split;[|exact Y]. split;[lia|]. split;[exact F|].
   intros n A. destruct (Nat.eq_dec n j) as [->|D];[exact W|apply T;lia].
Qed.
End CsrPathWindow.
