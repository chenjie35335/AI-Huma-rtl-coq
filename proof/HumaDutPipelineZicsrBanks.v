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
From Huma Require Import HumaDutPipelinePassiveBank HumaDutPipelineSeipSurvivor
 HumaDutPipelineSeipRegister HumaDutPipelineSeipKnownBus HumaDutPipelineSeipOff
 HumaDutCsrPathRequest HumaDutCsrPathField HumaDutCsrPathHead HumaDutCsrPathCommit.
From Huma Require Import HumaDutPipelineZicsrRead HumaDutPipelineFenceNext HumaDutPipelineFenceRvc
 HumaDutMatchFtqLogic HumaDutEpcTrace HumaDutRedirect HumaDutNpcRob HumaDutLdStep.
From Huma Require Import HumaDutCsrPathMarkAddress.
From Huma Require Import HumaDutPipelineZicsrAddress HumaDutPipelineZicsrProducer
 HumaDutCsrPathReadFamily HumaDutCsrNormalReadResult HumaDutCsrPathGpr HumaDutCsrPathDenied
 HumaDutCsrNormalImmediate HumaDutArbReplay HumaDutUValue HumaDutRobDonePhysical
 HumaDutPipelineSeipProgress.
From Huma Require Import HumaDutPipelineZicsrValue HumaDutPipelineSeipBundle HumaDutCsrPathBundle
 HumaDutCsrPathRoute HumaDutCsrPathBank HumaDutBankStep HumaDutBankPins HumaDutCsrNormalBank
 HumaDutCsrPathZicsr HumaDutCsrPrecise HumaDutCsrExact HumaDutCsrPins HumaDutStatusRoute
 HumaDutCsrPathTerminal HumaDutCsrNormalRead HumaEmbed.
From Huma Require Import HumaDutPipelineZicsrWrite HumaDutCsrWrite HumaDutCsrPathBank.
From Huma Require Import HumaDutPipelineZicsrSide.
From Huma Require Import HumaDutCsrNormalRead.
Module PipelineZicsrBanks.
Definition plain a := In a PipelineZicsrSide.targets.
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst (s (S j)).
Let old:=fst (s j).
Let i:=Slots.slot (env (S j)).
Hypothesis L:DutTrace.legal start env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis T:LdEnable.trap old=false.
Hypothesis Arb:CsrIrq.arbitration old st.
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis K:CsrPathRequest.candidate x=true.
Hypothesis A:In (bitSlice x 20 32) PipelineSeipKnownBus.addresses.


Hypothesis W:CsrPathRequest.write x=true.
Hypothesis O:CsrPathBundle.operands env s j old x.
Let M:=fun _:CsrIrq.taken old=false => proj1 (PipelineWidth.instruction _ _ _ _ L N E).
Let Active:=StoreRetirement.active _ _ _ _ L E.
Hypothesis D:plain (bitSlice x 20 32).
Let Off:=PipelineZicsrSide.off _ _ _ _ L E N T Arb K A W O D.
Lemma masks:
 (PhysicalEvent.passes st 37 <-> Seip.stable (env j) old) /\
 (PhysicalEvent.passes st 51 <-> Seip.stable (env j) old).
Proof.
 destruct (Off 0x344 ltac:(cbn;intuition discriminate)) as [V P].
 destruct (Off 0x144 ltac:(cbn;intuition discriminate)) as [U Q].
 pose proof (CsrPathCommit.quiet _ _ _ _ L E V U (fun _=>conj P Q)) as Y.
 pose proof (CsrPathZicsr.aliases _ _ _ _ L Active) as X.
 pose proof (CsrPathCommit.passive _ _ _ _ L E P) as Z.
 pose proof (PipelineZicsrRead.pin _ _ _ _ L E N T K A) as B.
 unfold st,old. rewrite (proj1 X),(proj2 X),Y,Z,B. tauto.
Qed.
Lemma enable: PhysicalEvent.passes st 38 /\ PhysicalEvent.passes st 50.
Proof.
 destruct (Off 0x304 ltac:(cbn;intuition discriminate)) as [V P].
 destruct (Off 0x104 ltac:(cbn;intuition discriminate)) as [U Q].
 pose proof (proj2 (CsrNormalMasks.transitions _ _ _ _ L Active)) as Y. fold old st i in Y.
 pose proof (CsrAlias.aliases _ _ _ _ 38 50 L ltac:(right;left;reflexivity)) as Alias.
 change (PhysicalEvent.passes st 38 <-> PhysicalEvent.passes st 50) in Alias.
 enough (Z:PhysicalEvent.passes st 38) by exact (conj Z (proj1 Alias Z)).
 refine (CsrRoute.on_trace _ _ _ _ _ _ L pin38 ltac:(lia) (PhysicalCsr.transfer _ _ _ (Y _))).
 unfold CsrNormalMasks.check38,CsrNormalMasks.active38,CsrNormalInject.writes.
 fold old st in P,Q,V,U. rewrite V,U,P,Q. destruct (CsrRoute.terminal st i);discriminate.
Qed.
Lemma extra (More:PipelineZicsrSide.special st (bitSlice x 20 32)) n f c : PhysicalCsr.registered n=Some f -> CsrNormalPins.lookup n=Some c ->
 CsrRoute.wiring n f -> (17<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof.
 intros R B Y Range.
 assert (Class:(n=39%nat /\ BankPins.addr c=0x341) \/ (n=47%nat /\ BankPins.addr c=0x141) \/
  (BankPins.addr c<>0x341 /\ BankPins.addr c<>0x141)).
 { clear -B. repeat first [discriminate|destruct n].
   all: inversion B;subst c;first [left;split;reflexivity|right;left;split;reflexivity|right;right;split;discriminate]. }
 destruct (Z.eq_dec (bitSlice x 20 32) (BankPins.addr c)) as [Eq|Eq].
 { destruct Class as [[-> V]|[[-> V]|V]].
   - exact (proj1 (proj2 (proj2 (proj2 More))) (eq_trans Eq V)).
   - exact (proj1 (proj2 (proj2 (proj2 (proj2 More)))) (eq_trans Eq V)).
   - refine (CsrRoute.on_trace _ _ _ _ _ _ L Y Range (PhysicalCsr.transfer _ _ _
       (CsrNormalMisaLink.reduce _ _ _ _ L Active Arb M n f R _))).
     refine (CsrPathBank.remaining _ _ _ _ L E Arb M
       (PipelineZicsrWrite.ready _ _ _ _ L E N T Arb K A W O) n f c B T _).
     intro. rewrite (proj2 (PipelineZicsrWrite.address _ _ _ _ L E N T Arb K A W O)). fold i x. rewrite Eq.
     unfold CsrPathBank.epc. tauto. }
 refine (CsrRoute.on_trace _ _ _ _ _ _ L Y Range (PhysicalCsr.transfer _ _ _
   (CsrNormalMisaLink.reduce _ _ _ _ L Active Arb M n f R _))).
 unfold CsrNormalMisaLink.requirement. fold old st i. rewrite B,T. intros _.
 refine (CsrPathBank.core _ _ _ _ L E Arb M
   (PipelineZicsrWrite.ready _ _ _ _ L E N T Arb K A W O) c (CsrNormalRead.normal _ _ B) _).
 rewrite (proj1 (PipelineZicsrWrite.off _ _ _ _ L E N T Arb K A W O _ Eq)). discriminate.
Qed.
Theorem bank (Hold:PipelineZicsrSide.kept old (bitSlice x 20 32)) (More:PipelineZicsrSide.special st (bitSlice x 20 32)) n : (26<=n<=61)%nat ->
 (PhysicalEvent.passes st n <-> (n=37%nat \/ n=51%nat -> Seip.stable (env j) old)).
Proof.
 intro R.
 destruct (Nat.eq_dec n 37) as [->|X];[rewrite (proj1 masks);tauto|].
 destruct (Nat.eq_dec n 51) as [->|Y];[rewrite (proj2 masks);tauto|].
 split;[intros _ Z;lia|intro].
 pose proof (PipelineZicsrSide.status _ _ _ _ L E N T Arb K A W O More) as status.
 assert (G:n=26%nat \/ n=27%nat \/ PipelineSeipPassive.scope n \/ n=33%nat \/ n=49%nat \/ In n [39;40;41;45;47;48]%nat)
   by (unfold PipelineSeipPassive.scope,BankRead.checked;cbn;lia).
 destruct G as [->|[->|[B|[->|[->|J]]]]].
 - exact (PhysicalEvent.trace _ _ _ _ L (fun _=>CsrIrq.event _ _ _ _ L Arb) 26%nat ltac:(lia)).
 - exact (PipelinePassiveBank.privilege _ _ _ _ L E T Arb (PipelineZicsrRead.noreturn _ _ _ _ L E N K) (or_introl (proj1 (proj2 (PipelineZicsrRead.single _ _ _ _ L E N T K A))))).
 - destruct B as [BB|[BB|[BB|[->| ->]]]];try contradiction.
   + exact (PipelineZicsrSide.checked _ _ _ _ L E N T Arb K A W O D Hold More n BB).
   + exact (proj1 enable).
   + exact (proj2 enable).
 - exact status.
 - exact (proj1 (CsrAlias.aliases _ _ _ _ 33%nat 49%nat L (or_introl eq_refl)) status).
 - destruct J as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
   + exact (extra More 39%nat _ _ eq_refl eq_refl pin39 ltac:(lia)).
   + exact (extra More 40%nat _ _ eq_refl eq_refl pin40 ltac:(lia)).
   + exact (extra More 41%nat _ _ eq_refl eq_refl pin41 ltac:(lia)).
   + exact (extra More 45%nat _ _ eq_refl eq_refl pin45 ltac:(lia)).
   + exact (extra More 47%nat _ _ eq_refl eq_refl pin47 ltac:(lia)).
   + exact (extra More 48%nat _ _ eq_refl eq_refl pin48 ltac:(lia)).
Qed.
Theorem all :
 ((forall n,(26<=n<=61)%nat -> PhysicalEvent.passes st n) <-> PipelineZicsrSide.kept old (bitSlice x 20 32) /\ PipelineZicsrSide.special st (bitSlice x 20 32) /\ Seip.stable (env j) old).
Proof.
 split.
 - intro X. split.
   + exact (proj1 (PipelineZicsrSide.pair _ _ _ _ L E N T Arb K A W O D)
       (conj (X 28%nat ltac:(lia)) (X 32%nat ltac:(lia)))).
   + split;[unfold PipelineZicsrSide.special;repeat split;intro;apply X;lia|].
     exact (proj1 (proj1 masks) (X 37%nat ltac:(lia))).
 - intros [H [U P]] n B. exact (proj2 (bank H U n B) (fun _=>P)).
Qed.
End Trace.
End PipelineZicsrBanks.
