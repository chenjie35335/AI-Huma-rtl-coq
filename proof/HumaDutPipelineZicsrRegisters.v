From Huma Require Import HumaDutPipelineZicsrGrant.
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
From Huma Require Import HumaDutPipelineZicsrValue HumaDutCsrPathHeld HumaDutCsrPathTrapHeld
 HumaDutCsrPathAliasRead HumaDutCsrPathReadBanks HumaDutCsrPathMachineHeld.
From Huma Require Import HumaDutCsrNormalMisa HumaDutCsrNormalMisaValue HumaDutStatusShadow
 HumaDutTrapNextVector HumaDutCsrPathCommit HumaDutCsrPathSStatus.
Module PipelineZicsrRegisters.
Import CsrPathReadBanks CsrPathHeld CsrPathTrapHeld CsrPathMachineHeld CsrPathAliasRead CsrPathReadFamily.
Definition shared c := Stable (Shared c).
Definition machine c := Stable (Machine c).
Definition columns := [machine MTVec;shared (Trap MEPC);shared (Trap MCause);machine MIE;
 Changing MIP;shared (Trap MTVal);shared MScratch;machine MStatus;shared MIDeleg;
 shared MEDeleg;shared (Trap SEPC);shared STVec;shared (Trap SCause);shared SScratch;
 shared (Trap STVal);SStatus;Changing SIE;Changing SIP;shared SATP;Hart;machine MISA].
Definition field a:=match find (fun f=>address f=?a) columns with Some f=>f | None=>Hart end.
Lemma lookup a:In a PipelineSeipKnownBus.addresses -> a=address (field a).
Proof.
 assert (Table:forallb (fun v=>v=?address (field v)) PipelineSeipKnownBus.addresses=true)
    by (vm_compute;reflexivity).
 intro A. exact (proj1 (Z.eqb_eq _ _) (proj1 (forallb_forall _ _) Table _ A)).
Qed.
Definition view env s j i f :=
 match f with
 | Changing MIP | Changing SIP => protected env s j (RobPhysical.index (fst (s j)) i) f
 | Stable (Machine MTVec) => Z.testbit (word (fst(s j)) 235475) 1=false
 | Stable (Machine MISA) => Z.land (word (fst(s j)) 235483) 0x3c000000=0
 | Stable (Machine MStatus) => StatusShadow.hidden (word (fst(s j)) 235490)=0
 | SStatus => Z.land (word (fst(s j)) 235490) 0x80000011=0
 | _ => compatible s j f
 end.
Lemma current start env s j i f: DutTrace.legal start env s j -> j<>O ->
 view env s j i f -> compatible s j f.
Proof.
 destruct j as [|k];[contradiction|]. intros L _.
 destruct f as [[c|[]]|[]| | ];try exact (fun H=>H);try exact (fun _=>I).
 - change (Z.testbit (TrapNextVector.current (fst(s(S k))) true) 1=false -> compatible s (S k) (machine MTVec)).
   rewrite (TrapNextVector.reconstruct_vector _ _ _ _ true L). unfold TrapNextVector.last_value.
   intros Q t T. now rewrite T in Q.
 - change (Z.land (word (fst(s(S k))) 235483) 0x3c000000=0 -> compatible s (S k) (machine MISA)).
   rewrite (CsrNormalMisa.replay _ _ _ _ L ltac:(lia)).
   intros Q t T. now rewrite (PipelineZicsrGrant.recent _ _ _ T) in Q.
 - exact (proj1 (StatusShadow.exact_mask _ _ _ _ L)).
 - intros Q t T. pose proof (StatusShadow.replay _ _ _ _ L) as R.
   apply (f_equal (fun z=>Z.land z 0x80000011)) in R.
   unfold StatusShadow.hidden,StatusShadow.written in R. cbn beta in R.
   rewrite <- !Z.land_assoc,StatusShadow.origin,T in R.
   change (Z.land (word (fst(s(S k))) 235490) 0x80000011 =
     Z.land (word (fst(s t)) 323818) 0x80000011) in R. exact (eq_trans (eq_sym R) Q).
Qed.
Lemma aligned start env s j i f : DutTrace.legal start env s j -> j<>O -> view env s j i f ->
 compatible s j f /\ protected env s j (RobPhysical.index (fst (s j)) i) f.
Proof.
 intros L B H. destruct f as [c|[]| | ];split;try exact H;try exact I;
   try exact (current _ _ _ _ i _ L B H);intros t m O0 q Q C;exact I.
Qed.
Definition ready env s j i x := bitSlice x 7 12<>0 ->
 CsrNormalReadResult.rv32 (fst(s(S j))) /\ view env s j i (field (bitSlice x 20 32)).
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



Theorem registers : ready env s j i x -> forall n,(67<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof.
 intro R. destruct (Z.eq_dec (bitSlice x 7 12) 0) as [Z|NZ].
 - exact (PipelineZicsrAddress.zero _ _ _ _ L E N T Arb K A Z).
 - destruct (R NZ) as [Width V]. destruct (aligned _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) (CsrPathCommit.positive _ _ _ _ L E) V) as [Align Protect].
   exact (PipelineZicsrValue.registers _ _ _ _ L E N T Arb K A _ (lookup _ A) Width Align Protect).
Qed.
End Trace.
End PipelineZicsrRegisters.
