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

From Huma Require Import HumaDutPipelineSeipFailure.
Module PipelineSeipDelta.
Import Sequential NormalBank PhysicalEvent CsrRoute.
Lemma bits x b c :
 Z.lxor (CsrNormalInject.packed x b) (CsrNormalInject.packed x c) =
 (if xorb b c then 0x200 else 0).
Proof.
 unfold CsrNormalInject.packed,IrqBits.piece.
 destruct b,c,(Z.testbit x 5),(Z.testbit x 1);reflexivity.
Qed.
Definition delta (env:nat->State) (s:nat->IFF) j i :=
 (terminal (fst (s (S j))) i && flag (env j) 6 &&
 xorb (flag (env j) 5) (CsrPathCommand.previous env s j))%bool.
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst (s (S j)).
Let old:=fst (s j).
Let i:=Slots.slot (env (S j)).
Hypothesis L:DutTrace.legal start env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Lemma triggered :
 delta env s j i = true <-> PipelineSeipFailure.incident env s j i.
Proof.
 unfold delta,i. rewrite <- (PipelineSeipFailure.known _ _ _ _ _
  (DutEdge.previous _ _ _ _ L) (PipelineSeipFailure.positive _ _ _ _ L E)).
 unfold KnownMismatch.seip. rewrite !andb_true_iff, (CsrPathExact.terminal_iff _ _ _ _ L E).
 assert (H:forall x y,xorb x y=true <-> x<>y) by (intros [] [];cbn;intuition congruence). rewrite H. tauto.
Qed.
Lemma raw :
 flag old 57254=false ->
 word st 232787=CsrNormalInject.packed (word old 235487)
   (if flag (env j) 6 then flag (env j) 5 else Z.testbit (word old 235487) 9).
Proof.
 intro W. pose proof (CsrNormalInject.captured37 _ _ _ _ L) as P. fold st old in P.
 rewrite P. unfold CsrNormalInject.mip,CsrNormalInject.raw,CsrNormalInject.writes,CsrReadonly.write.
 rewrite W. reflexivity.
Qed.
Lemma reference :
 BankRef.enabled st 0x144=false -> BankRef.enabled st 0x344=false ->
 word st 100545=word st 232774.
Proof.
 intros U M. pose proof (StoreRetirement.active _ _ _ _ L E) as A.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj2 (CsrNormalAlias.reference37 d st H A)) as Ref.
 change (sfind 100545 st = value 32 (CsrNormalAlias.value37 st)) in Ref.
 unfold CsrNormalAlias.value37 in Ref. rewrite U,M in Ref.
 unfold word at 1;rewrite Ref;reflexivity.
Qed.
Lemma difference :
 flag old 57254=false -> word st 100545=word st 232774 ->
 Z.lxor (sampled st i bank37) (word st 100545) =
 (if delta env s j i then 0x200 else 0).
Proof.
 intros W R. rewrite R. unfold delta. fold st.
 change (sampled st i bank37) with (if terminal st i then word st 232787 else word st 232774).
 destruct (terminal st i);[|apply Z.lxor_nilpotent].
 pose proof (proj1 (IrqSample.captured _ _ _ _ L)) as B. fold old st in B.
 rewrite (raw W),B,<-(IrqBits.smask 32 _ (or_intror eq_refl)).
 change (IrqBits.sshape 32 (word old 235487)) with
 (CsrNormalInject.packed (word old 235487) (Z.testbit (word old 235487) 9)).
 rewrite bits. pose proof (PipelineSeipFailure.positive _ _ _ _ L E) as J.
 assert (H:Z.testbit (word old 235487) 9=CsrPathCommand.previous env s j).
 { destruct j;[lia|]. exact (CsrPathCommand.history _ _ _ _ (DutEdge.previous _ _ _ _ L)). }
 rewrite H. destruct (flag (env j) 6);[reflexivity|].
 destruct (CsrPathCommand.previous env s j);reflexivity.
Qed.
Theorem ordinary : common old st i (fetch env s j i) ->
 Z.lxor (sampled st i bank37) (word st 100545) =
 (if delta env s j i then 0x200 else 0).
Proof.
 intro C. pose proof (StoreRetirement.active _ _ _ _ L E) as A.
 pose proof (BankRead.quiet_fetch _ _ _ _ L A (NormalBank.passive _ _ _ _ L C)) as Q.
 apply difference;[exact (NormalBank.disabled _ _ _ _ L C)|].
 apply reference;apply BankRead.off;exact Q.
Qed.
End Trace.
End PipelineSeipDelta.
