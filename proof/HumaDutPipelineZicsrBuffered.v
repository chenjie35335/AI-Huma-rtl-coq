From Huma Require Import HumaDutPipelineZicsrFetch.
From Huma Require Import HumaDutPipelineZicsrSide.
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
From Huma Require Import HumaDutFenceNextSlot HumaDutNormalBank HumaDutCsrPathExact HumaDutPipelineSeipPassive.
From Huma Require Import HumaDutPipelineFenceCsr HumaDutPipelineWidth HumaDutFenceNextControl
 HumaDutRobDoneGrant HumaDutRobDoneSpan HumaDutWbBase HumaDutSeip HumaDutStqFastTypeQNoA.
From Huma Require Import HumaDutPipelineFenceBank HumaDutPipelineWalk HumaDutFenceNextFetch
 HumaDutWalkNextMode HumaDutFrontRetired HumaDutFrontTranslation HumaDutRefinement
 HumaDutWalkTrace HumaDutFetchValid HumaDutPipelineStable.
From Huma Require Import HumaDutLdStep.
From Huma Require Import HumaDutPipelineFenceDecode.
From Huma Require Import HumaDutPipelineZicsrPorts HumaDutPipelineZicsrAddress
 HumaDutPipelineZicsrNext HumaDutPipelineZicsrRead HumaDutPipelineFenceTop
 HumaDutCsrPathField HumaDutCsrPathRequest HumaDutPipelineSeipKnownBus
 HumaDutPipelineSeipSurvivor HumaDutPipelineTrapEvent HumaDutPipelineTrapFault
 HumaDutPipelineIrqAdmits HumaDutIrqExact HumaDutModeNextCause HumaDutFenceNextDenied.
From Huma Require Import HumaDutPipelineZicsrRegisters.
From Huma Require Import HumaDutPipelineZicsrTop HumaDutPipelineZicsrBanks
 HumaDutPipelineZicsrStale HumaDutPipelineZicsrPermit HumaDutCsrPathBundle.
From Huma Require Import HumaDutPipelineZicsrGrant HumaDutCsrNormalImmediate HumaDutCsrNormalReadResult.
From Huma Require Import HumaDutPipelineZicsrPending.
From Huma Require Import HumaDutCsrPathPermit HumaDutCsrPathAccess.
From Huma Require Import HumaDutPipelineZicsrEnable.
From Huma Require Import HumaDutPipelineZicsrEpc HumaDutPipelineZicsrDelegate HumaDutPipelineZicsrVector HumaDutCsrNormalPins.
From Huma Require Import HumaDutPipelineStatusDelta HumaDutPipelineStatusWrite.
From Huma Require Import HumaDutPipelineZicsrReturn.
From Huma Require Import HumaDutPipelineZicsrReadOnly.
From Huma Require Import HumaDutPipelineZicsrWideTrap HumaDutPipelineZicsrWideBank HumaDutPipelineWideMasks.
From Huma Require Import HumaDutPipelineZicsrRetire HumaDutPipelineZicsrReadState HumaDutPipelineZicsrBankPrior
 HumaDutPipelineZicsrReadPending HumaDutPipelineZicsrReadTrap HumaDutPipelineStaleMasks HumaDutCsrNormalPort HumaDutCsrNormalBitMatch.
From Huma Require Import HumaDutPipelineZicsrBefore HumaDutPipelineZicsrBypass HumaDutPipelineZicsrSample.
From Huma Require Import HumaDutCsrReadonly HumaDutCsrWrite HumaDutBankRead HumaDutBankPins
 HumaDutCsrPathTrapHeld HumaDutCsrPathWrite HumaDutCsrNormalInject HumaDutCsrNormalFinal
 HumaDutPipelineZicsrReadTrap HumaDutPipelineZicsrReadPending HumaDutPipelineStaleMasks HumaDutStatusRoute
 HumaDutTrapNextIrq HumaDutLoadCore HumaDutSeip.
Module PipelineZicsrBuffered.
Import LoadLogic.
Section Step.
Variable old:State.
Let a:=word old 235494.
Let v:=word old 323818.
Hypothesis fire:flag old 57254=true.
Lemma selected k:CsrReadonly.write old k=true <-> a=k.
Proof. unfold CsrReadonly.write. rewrite fire,andb_true_l,Z.eqb_eq. reflexivity. Qed.
Definition prior k:=match k with
 | 0x301=>235483 | 0xf14=>235482 | 0x340=>235489 | 0x305=>235475
 | 0x302=>235492 | 0x303=>235491 | 0x105=>235477 | 0x140=>235479 | 0x180=>235481
 | 0x341=>235484 | 0x342=>235485 | 0x343=>235488 | 0x142=>235478 | 0x141=>235476 | 0x143=>235480
 | _=>0 end.
Definition data k:=if k=?0x303 then word old 57389 else v.
Definition stable:=prior a<>0 -> data a=word old (prior a).
Lemma at_addr k:stable -> a=k -> prior k<>0 -> data k=word old (prior k).
Proof. intros U <-;exact U. Qed.
Lemma reverse:stable -> PipelineZicsrBankPrior.retained old /\ PipelineZicsrReadTrap.unchanged old.
Proof.
 intro S0. split.
 - split.
   + split;intro W;apply selected in W;exact (at_addr _ S0 W ltac:(discriminate)).
   + intros n c _ B _ W. apply selected in W.
     revert B W. repeat first [discriminate|destruct n].
     all:intros B W;inversion B;subst c;exact (at_addr _ S0 W ltac:(discriminate)).
 - intros f W. apply selected in W. destruct f;exact (at_addr _ S0 W ltac:(discriminate)).
Qed.
Lemma forward:PipelineZicsrBankPrior.retained old -> PipelineZicsrReadTrap.unchanged old -> stable.
Proof.
 intros [[M H] B] T. unfold stable.
 assert (Keys:forall k,prior k<>0 -> In k
   [0x301;0xf14;0x340;0x305;0x302;0x303;0x105;0x140;0x180;0x341;0x342;0x343;0x142;0x141;0x143]).
 { intro k. unfold prior. repeat match goal with
   | |-context[match ?t with _=>_ end] => destruct t;try solve [intros U;contradiction U;reflexivity]
   end;cbn [In];intuition discriminate. }
 intro V. specialize (Keys _ V). cbn [In] in Keys.
 repeat destruct Keys as [D|Keys];try contradiction.
 all: symmetry in D;rewrite D.
 - exact (M (proj2 (selected _) D)).
 - exact (H (proj2 (selected _) D)).
 - exact (B 34%nat BankPins.csr34 ltac:(unfold BankRead.checked;lia) eq_refl eq_refl (proj2 (selected _) D)).
 - exact (B 35%nat BankPins.csr35 ltac:(unfold BankRead.checked;lia) eq_refl eq_refl (proj2 (selected _) D)).
 - exact (B 42%nat BankPins.csr42 ltac:(unfold BankRead.checked;lia) eq_refl eq_refl (proj2 (selected _) D)).
 - exact (B 43%nat BankPins.csr43 ltac:(unfold BankRead.checked;lia) eq_refl eq_refl (proj2 (selected _) D)).
 - exact (B 46%nat BankPins.csr46 ltac:(unfold BankRead.checked;lia) eq_refl eq_refl (proj2 (selected _) D)).
 - exact (B 52%nat BankPins.csr52 ltac:(unfold BankRead.checked;lia) eq_refl eq_refl (proj2 (selected _) D)).
 - exact (B 53%nat BankPins.csr53 ltac:(unfold BankRead.checked;lia) eq_refl eq_refl (proj2 (selected _) D)).
 - exact (T CsrPathTrapHeld.MEPC (proj2 (selected _) D)).
 - exact (T CsrPathTrapHeld.MCause (proj2 (selected _) D)).
 - exact (T CsrPathTrapHeld.MTVal (proj2 (selected _) D)).
 - exact (T CsrPathTrapHeld.SCause (proj2 (selected _) D)).
 - exact (T CsrPathTrapHeld.SEPC (proj2 (selected _) D)).
 - exact (T CsrPathTrapHeld.STVal (proj2 (selected _) D)).
Qed.
Definition aliases:=
 (a=0x300 \/ a=0x100 -> StatusRoute.same_bits old (a=?0x300)) /\
 (a=0x304 \/ a=0x104 ->
  let mask:=TrapNextIrq.mask (a=?0x304) (word old 235491) in
  Z.land (word old 235486) mask=Z.land v mask).
Lemma masks:PipelineStaleMasks.ok33 old /\ PipelineStaleMasks.ok38 old <-> aliases.
Proof.
 unfold PipelineStaleMasks.ok33,PipelineStaleMasks.ok38,CsrNormalFinal.hit,CsrNormalInject.writes,
  TrapNextIrq.mw,CsrReadonly.write.
 rewrite fire,!andb_true_l,!orb_true_iff,!Z.eqb_eq. reflexivity.
Qed.
Variable pins:State.
Definition pins_ok:=if (a=?0x344)||(a=?0x144) then PipelineZicsrReadPending.same_bits pins old
 else Seip.stable pins old.
Lemma pending:PipelineZicsrReadPending.same_bits pins old <-> pins_ok.
Proof.
 unfold pins_ok. destruct ((a=?0x344)||(a=?0x144)) eqn:D;[reflexivity|].
 unfold PipelineZicsrReadPending.same_bits,CsrPathWrite.pending,CsrPathWrite.machine,
  CsrPathWrite.supervisor,CsrReadonly.write,Seip.stable;cbv zeta.
 rewrite fire,!andb_true_l. fold a. rewrite D. destruct (flag pins 6);intuition discriminate.
Qed.
Definition retained:=stable /\ aliases /\ pins_ok.
Theorem exact:PipelineZicsrBefore.retained pins old <-> retained.
Proof.
 unfold PipelineZicsrBefore.retained,retained. rewrite <-masks,<-pending.
 split.
 - intros (B&T&S0&W&Y). exact (conj (forward B T) (conj (conj S0 W) Y)).
 - intros (U&[S0 W]&Y). destruct (reverse U) as [B T]. exact (conj B (conj T (conj S0 (conj W Y)))).
Qed.
End Step.
End PipelineZicsrBuffered.
