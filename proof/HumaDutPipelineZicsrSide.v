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
Module PipelineZicsrSide.
Definition targets := [0x340;0x140;0x105;0x180;0x342;0x343;0x142;0x143;0x341;0x141;0x301;0x302;0x303;0x305;0x300;0x100].
Lemma missing n a : Unimplemented.address n=Some a -> ~ In a targets.
Proof.
 assert (F:forallb (fun k=>match Unimplemented.address k with
  | Some x => negb (existsb (Z.eqb x) targets) | None=>true end) (seq 0 62)=true)
   by (vm_compute;reflexivity).
 intros E I. assert (B:(n<62)%nat).
 { destruct (le_dec 62 n);[|lia]. replace n with (62+(n-62))%nat in E by lia. discriminate. }
 pose proof (proj1 (forallb_forall _ _) F n (proj2 (in_seq 62 0 n) ltac:(lia))) as P. cbn beta in P.
 rewrite E in P. apply negb_true_iff in P. assert (Z:existsb (Z.eqb a) targets=true)
 by (apply existsb_exists;exists a;split;[exact I|apply Z.eqb_refl]). congruence.
Qed.
Definition special st a :=
 (a=0x302 -> PhysicalEvent.passes st 42) /\
 (a=0x303 -> PhysicalEvent.passes st 43) /\
 (a=0x305 -> PhysicalEvent.passes st 35) /\
 (a=0x341 -> PhysicalEvent.passes st 39) /\
 (a=0x141 -> PhysicalEvent.passes st 47) /\
 (a=0x300 \/ a=0x100 -> PhysicalEvent.passes st 33).
Lemma unshared n c st : BankPins.lookup n=Some c -> CsrNormalBank.shared n=false ->
 special st (BankPins.addr c) -> PhysicalEvent.passes st n.
Proof.
 repeat first [discriminate|destruct n].
 all: intros H _;inversion H;subst c;intros (X&Y&Z&_);
   first [apply X;reflexivity|apply Y;reflexivity|apply Z;reflexivity].
Qed.
Definition kept old a:=a=0x301 -> word old 323818=word old 235483.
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

Hypothesis D: In (bitSlice x 20 32) targets.
Lemma address:word st 216475=bitSlice x 20 32 /\ word old 235494=bitSlice x 20 32.
Proof. exact (PipelineZicsrWrite.address _ _ _ _ L E N T Arb K A W O). Qed.
Lemma off a:~In a targets -> BankRef.enabled st a=false /\ CsrReadonly.write old a=false.
Proof. intro H. apply (PipelineZicsrWrite.off _ _ _ _ L E N T Arb K A W O). intro B. apply H. rewrite <-B. exact D. Qed.
Lemma pair:(PhysicalEvent.passes st 28 /\ PhysicalEvent.passes st 32 <-> kept old (bitSlice x 20 32)).
Proof.
 pose proof (PipelineZicsrWrite.grant _ _ _ _ L E N T K A W O) as G. fold old i in G.
 pose proof (CsrPathRoute.dut _ _ _ _ L E 0x301) as J. fold old st i in J.
 rewrite (proj2 address),G in J.
 pose proof (proj2 (proj2 (PipelineZicsrRead.single _ _ _ _ L E N T K A))) as C.
 pose proof (proj2 (CsrPathExact.terminal_iff _ _ _ _ L E) C) as T0. fold st i in T0.
 rewrite T0,!andb_true_l in J.
 destruct (off 0xf14 ltac:(cbn;intuition discriminate)) as [_ Z].
 unfold st. rewrite (CsrPrecise.readonly _ _ _ _ L Active).
 change ((CsrRoute.terminal st i=true -> CsrWrite.hold old) <-> kept old (bitSlice x 20 32)).
 unfold CsrWrite.hold,kept. rewrite T0,J,Z,Z.eqb_eq. intuition discriminate.
Qed.
Hypothesis Hold:kept old (bitSlice x 20 32).
Hypothesis More:special st (bitSlice x 20 32).
Lemma checked n: BankRead.checked n -> PhysicalEvent.passes st n.
Proof.
 intro B. destruct (BankRead.classify n B) as [Y|[->|[->|[[a U]|[c [F R]]]]]].
 - exact (HumaEmbed.identity_ports _ _ _ _ _ L Y).
 - exact (proj1 (proj2 pair Hold)).
 - exact (proj2 (proj2 pair Hold)).
 - refine (proj2 (CsrExact.exact_bank _ _ _ _ L Active) _ n a U).
   intros m b G S0. exfalso. apply (missing _ _ G).
   assert (V:word st 216475=b) by (unfold st,word;rewrite (proj2 S0);reflexivity).
   rewrite <-V,(proj1 address). exact D.
 - destruct (Z.eq_dec (bitSlice x 20 32) (BankPins.addr c)) as [X|X].
   + destruct (CsrNormalBank.shared n) eqn:U.
     * exact (PipelineZicsrWrite.port _ _ _ _ L E N T Arb K A W O n c F R
         ltac:(unfold BankRead.checked in B;lia) ltac:(congruence)).
     * rewrite X in More. exact (unshared _ _ st F U More).
   + apply (PipelineZicsrWrite.port _ _ _ _ L E N T Arb K A W O n c F R ltac:(unfold BankRead.checked in B;lia)).
     exact (fun _=>X).
Qed.
Lemma status:PhysicalEvent.passes st 33.
Proof.
 destruct (Z.eq_dec (bitSlice x 20 32) 0x300) as [U|U];
   [exact (proj2 (proj2 (proj2 (proj2 (proj2 More)))) (or_introl U))|].
 destruct (Z.eq_dec (bitSlice x 20 32) 0x100) as [V|V];
   [exact (proj2 (proj2 (proj2 (proj2 (proj2 More)))) (or_intror V))|].
 apply (StatusRoute.on_trace _ _ _ _ L E Arb M).
 change (StatusRoute.unrelated s j old i). unfold StatusRoute.unrelated. cbv zeta.
 pose proof (PipelineZicsrValue.related _ _ _ _ L E N) as Y. fold old i x in Y.
 rewrite Y. split;[exact T|]. split;[exact (PipelineZicsrRead.decoded _ _ _ _ L E N T K A)|].
 assert (X:bitSlice x 20 32<>0x300 /\ bitSlice x 20 32<>0x100) by tauto.
 split;[tauto|]. split;[tauto|]. unfold StatusRoute.retained_status. cbv zeta. intros _ q _ _ _. rewrite (proj2 address). split;intuition.
Qed.
End Trace.
End PipelineZicsrSide.
