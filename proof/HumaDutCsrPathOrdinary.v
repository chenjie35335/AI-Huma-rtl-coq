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
From Huma Require Import HumaDutCsrPathTerminal.
Module CsrPathOrdinary.
Import Sequential NormalBank PhysicalEvent CsrRoute.
Definition stable := CsrPathTerminal.unchanged.
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst (s (S j)).
Let old:=fst (s j).
Let i:=Slots.slot (env (S j)).
Hypothesis L:DutTrace.legal start env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis C:common old st i (fetch env s j i).
Definition permitted := terminal st i=true -> Seip.stable (env j) old.
Lemma masks :
 (passes st 37 <-> permitted) /\ (passes st 51 <-> permitted).
Proof.
 pose proof (CsrAlias.aliases _ _ _ _ 37 51 L ltac:(right;right;left;reflexivity)) as Alias.
 change (passes st 37 <-> passes st 51) in Alias. rewrite <-Alias.
 enough (X:passes st 37 <-> permitted) by exact (conj X X).
 pose proof (StoreRetirement.active _ _ _ _ L E) as A.
 pose proof (BankRead.quiet_fetch _ _ _ _ L A (NormalBank.passive _ _ _ _ L C)) as Q.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (Slots.on_trace _ _ _ _ L) as [Bound R].
 rewrite (CsrPrecise.exact_value d st H 37 bank37 i A ltac:(lia) pin37 Bound (R _ (proj1 pin37))).
 pose proof (proj2 (CsrNormalAlias.reference37 d st H A)) as Ref.
 change (sfind 100545 st = value 32 (CsrNormalAlias.value37 st)) in Ref.
 unfold CsrNormalAlias.value37 in Ref. fold st in Q. rewrite !(BankRead.off st _ Q) in Ref.
 assert (Z: word st 100545=word st 232774) by (unfold word at 1;rewrite Ref;reflexivity).
 unfold sampled,permitted. change ((if terminal st i then word st 232787 else word st 232774)=word st 100545 <-> (terminal st i=true -> Seip.stable (env j) old)).
 rewrite Z. destruct (terminal st i).
 - pose proof (TrapNextSeip.captured_iff _ _ _ _ L (NormalBank.disabled _ _ _ _ L C)) as X. fold old st in X. rewrite X. tauto.
 - split;[intros _ J;discriminate|reflexivity].
Qed.
Hypothesis main:forall n,(17<=n<=24 \/ 62<=n<=70)%nat -> passes st n.
Theorem all_ports :
 Refinement.translation env s j i -> (PhysicalChecker.checked st <-> permitted).
Proof.
 intro T. split.
 - intro X. apply (proj1 (proj1 masks)).
   apply Forall_forall. intros p I.
   apply (proj1 (Forall_forall _ _) X p). apply in_concat.
   exists (nth 37 checker_ports []). split;[apply nth_In;vm_compute;lia|exact I].
 - intro F. exact (NormalBank.checker _ _ _ _ L E C main T (fun U=>proj1 (stable _ _) (F U))).
Qed.
End Trace.
End CsrPathOrdinary.
