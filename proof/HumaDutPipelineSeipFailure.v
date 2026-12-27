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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutFetchLine.

From Huma Require Import HumaDutSeqFetch HumaDutPclenShared HumaDutMatchSource
 HumaDutMatchFtqRead HumaDutMatchFtqOrigin HumaDutMatchFront HumaDutStq
 HumaDutNpcTrace HumaDutGprOrigin HumaDutGprOriginCert HumaDutGprCommit
 HumaDutGprSplit HumaDutGprTrace HumaDutNoWriteTrace HumaDutNoWrite HumaDutWb
 HumaDutGprAddr HumaDutGprData HumaDutRobFlags HumaDutRetire HumaDutCsrIrq
 HumaDutRobMask HumaDutReadTrace HumaDutStqProtocol HumaDutChecker HumaDutMatchReplay.

From Huma Require Import HumaDutSequential HumaDutGprPermit HumaDutGprOriginLink HumaDutGprOriginMatch.


From Huma Require Import HumaDutGrant HumaDutBankRead HumaDutCsrRead HumaDutLdEnable
 HumaDutModeNext HumaDutModeNextFlush HumaDutModeStep HumaDutTrapAgreement HumaDutTrapCases HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrSlots0 HumaDutCsr HumaDutModePolicy HumaDutCsrNormalMasks HumaDutCsrNormalFinal HumaDutCsrNormalInject HumaDutModeEvent HumaDutCsrAlias HumaDutBankRef HumaDutCsrReadonly HumaDutCsrSlots1 HumaDutCsrCommands HumaDutTransactions HumaDutCsrNormalMisaLink HumaDutCsrNormalPins HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4 HumaDutStoreRetirement HumaDutFenceNextEntry HumaDutFenceNextDenied HumaDutFence.
From Huma Require Import HumaDutParcels HumaDutWalkPorts HumaDutRefinement
 HumaDutPtwNextRefRecords HumaDutPtwNextIwalk HumaDutPtwNextLookupRecords HumaDutPtwNextItlb
 HumaDutPtwNextRetire HumaDutWalkNextIqRoute HumaDutWalkNextIqOrigin HumaDutWalkNextMode
 HumaDutWalkNextBareReply HumaDutPtwNextRecords.
From Huma Require Import HumaDutNormalBank HumaDutTrapNextSeip HumaDutCsrNormalAlias
 HumaDutSeip HumaDutCsrPrecise HumaDutCsrWrite HumaDutIrqCapture HumaDutIrqBits.
From Huma Require Import HumaDutCsrPathTerminal HumaDutCsrPathOrdinary HumaDutCsrPathCommand HumaDutRobDoneSpan
 HumaDutTrapNextEpc HumaDutTrapNextVector HumaDutTrapNextIrq HumaDutTrapNextAdmits.
From Huma Require Import HumaDutPipelineSeipOrigin HumaDutCsrPathExact HumaDutCsrPathCommit HumaDutKnownMismatch HumaDutCsrNormalHistory.

Module PipelineSeipFailure.
Import PipelineSeipOrigin.
Definition incident env (s:nat->IFF) j i:=
 RobSpan.count (fst(s j))=S i /\ flag (env j) 6=true /\
 exists t,origin env s j t (negb (flag (env j) 5)).
Lemma opposite init env s j b:DutTrace.legal init env s j -> (0<j)%nat ->
 (b<>CsrPathCommand.previous env s j <-> exists t,origin env s j t (negb b)).
Proof.
 intros L P. split.
 - intro D. replace (negb b) with (CsrPathCommand.previous env s j)
   by (destruct b,(CsrPathCommand.previous env s j);cbn [negb];congruence).
   exact (found _ _ _ _ L P).
 - intros [t R]. rewrite (replay _ _ _ _ _ R). destruct b;discriminate.
Qed.
Lemma known init env s j i:DutTrace.legal init env s j -> (0<j)%nat ->
 (KnownMismatch.seip env s j i <-> incident env s j i).
Proof. intros L P. unfold KnownMismatch.seip,incident. rewrite (opposite _ _ _ _ _ L P). reflexivity. Qed.
Lemma repeat_pin env s t i:
 flag (env t) 2=true -> flag (env t) 6=true -> flag (env (S t)) 5=flag (env t) 5 ->
 CsrPathExact.required env s (S t) i.
Proof. intros P V B _ _. rewrite step,line,P,V. exact B. Qed.
Definition conflict env s j i:=
 if effective s j then
 RobSpan.count (fst(s j))=S i /\ flag (env j) 6=true /\
 flag (env j) 5<>write (CsrNormalHistory.packet s j)
 else incident env s j i.
Lemma source env s j :
 CsrPathCommit.software env s j=
 (if effective s j then write (CsrNormalHistory.packet s j) else CsrPathCommand.previous env s j).
Proof.
 unfold CsrPathCommit.software,effective. rewrite command_bit.
 destruct (CsrPathCommand.accepts s j 0x344),(drives (CsrNormalHistory.packet s j));reflexivity.
Qed.
Lemma commit init env s j i:DutTrace.legal init env s j -> (0<j)%nat ->
 (CsrPathCommit.required env s j i <-> ~conflict env s j i).
Proof.
 intros L P. unfold CsrPathCommit.required,conflict. rewrite source.
 destruct (effective s j).
 - split.
   + intros R (T&V&D). exact (D (R T V)).
   + intros R T V. destruct (Bool.bool_dec (flag (env j) 5) (write (CsrNormalHistory.packet s j))) as [B|D].
     * exact B.
     * exfalso. exact (R (conj T (conj V D))).
 - rewrite <-(known _ _ _ _ _ L P),<-KnownMismatch.seip_iff. reflexivity.
Qed.
Import Sequential NormalBank PhysicalEvent CsrRoute.
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst (s (S j)).
Let old:=fst (s j).
Let i:=Slots.slot (env (S j)).
Hypothesis L:DutTrace.legal start env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Lemma positive : (0<j)%nat.
Proof.
 destruct j;[|lia]. pose proof (proj1 (proj2 E)) as R.
 destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & Z & _).
 discriminate (Retire.unique _ _ _ _ _ R Z).
Qed.
Hypothesis C:common old st i (fetch env s j i).
Theorem both :
 (passes st 37 <-> ~incident env s j i) /\ (passes st 51 <-> ~incident env s j i).
Proof.
 rewrite <-(known _ _ _ _ _ (DutEdge.previous _ _ _ _ L) positive),<-KnownMismatch.seip_iff.
 exact (CsrPathExact.masks _ _ _ _ L E C).
Qed.
End Trace.
End PipelineSeipFailure.
