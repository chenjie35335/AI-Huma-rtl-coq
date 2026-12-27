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
From Huma Require Import HumaDutPipelineIrqTarget HumaDutNpcNextStep HumaDutSeqTotal
 HumaDutSeqBranches HumaDutModeNextLegal HumaDutCsrNormalEpc HumaDutCsrNormalReadResult
 HumaDutCsrPathMachineValue HumaDutCsrPathMachineHeld HumaDutCsrPathReadValue HumaDutCsrPathHeld
 HumaDutCsrPathTrapHeld HumaDutStatusBits HumaDutRobDoneBase.
From Huma Require Import HumaDutRdStep HumaDutPipelineReturnHead HumaDutTrapPriority.
Module PipelineReturnNext.
Import Select Pack.
Definition epc old x:= word old (if x=?0x30200073 then 235484 else 235476).
Definition quantum old:=if bitSlice (word old 235483) 2 3=?0 then 4 else 2.
Definition aligned old x:=epc old x mod quantum old=0.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma length:flag st 72518=(bitSlice (word st 232775) 2 3=?0).
Proof.
 destruct (Z.eqb_spec (bitSlice (word st 232775) 2 3) 0) as [A|A].
 - exact (CsrNormalReadResult.compressed _ _ H A).
 - pose proof (proj2 (good_tap _ _ H 1 (Tap 232775 32 (Some 2) 846 809) ltac:(lia)
    ltac:(vm_compute;repeat constructor;discriminate))) as X.
   change (pick st 1 (Tap 232775 32 (Some 2) 846 809)) with (bitSlice (word st 232775) 2 3) in X.
   assert (B:bitSlice (word st 232775) 2 3=1) by (pose proof (bitSlice_bounds 2 3 (word st 232775)) as Q;change (0<=bitSlice (word st 232775) 2 3<2) in Q;lia).
   rewrite B in X.
   assert (Y:rd d st 66524 = value 8 16).
   { apply (compute _ _ H 66524 8 11 61 (VExprCond (tap_expr 1 (Tap 232775 32 (Some 2) 846 809))
      (RV.lit 8 16) (RV.lit 8 32)) 16 ltac:(vm_compute;reflexivity)).
     unfold ev,RV.resize,RV.cast in *. cbn [evalExpr]. rewrite X. reflexivity. }
   apply (ReadRoute.bit_value d st). apply (compute _ _ H 72518 1 42 269
    (test (node 66524) (RV.lit 8 32)) 0 ltac:(vm_compute;reflexivity)).
   unfold ev,test,RV.resize,RV.cast,node. cbn [evalExpr]. unfold rd in Y. now rewrite Y.
Qed.
Lemma high k x r j: 0<k<=2 -> located r j x 32 ->
 good d st 32 (CsrNormalEpc.high k x) (word st x / 2^k * 2^k).
Proof.
 intros K X. pose proof (StatusBits.slice_good _ _ H x k (32-k) _ _ X ltac:(lia) ltac:(lia) ltac:(lia)) as A.
 pose proof (join_value d st (32-k) k (StatusBits.slice x k (32-k)) (RV.lit k 0) _ 0
    ltac:(lia) ltac:(lia) (proj2 A) eq_refl) as Y.
 replace (32-k+k) with 32 in Y by lia.
 pose proof (CsrNormalEpc.range (StatusBits.field (word st x) k (32-k)) 0 k K) as Bound.
 assert (Q:parts (StatusBits.field (word st x) k (32-k)) 0 (32-k) k=word st x/2^k*2^k).
 { rewrite (Done.joined (32-k) k _ 0 ltac:(lia) ltac:(lia) (proj1 A) ltac:(destruct (Z.eq_dec k 1);[subst|replace k with 2 by lia];lia)).
   unfold StatusBits.field. replace (k+(32-k)) with 32 by lia. rewrite bitSlice_alt by lia.
   unfold bitSlice'. pose proof (proj1 (PhysicalPc.get d st H _ _ _ _ X)) as D.
   rewrite Z.add_0_r,Z.mod_small;[reflexivity|]. split.
   - apply Z.div_pos;[lia|apply Z.pow_pos_nonneg;lia].
   - apply Z.div_lt_upper_bound;[apply Z.pow_pos_nonneg;lia|]. rewrite <-Z.pow_add_r by lia. replace (k+(32-k)) with 32 by lia. exact (proj2 D). }
 rewrite Q in Bound,Y. exact (conj Bound Y).
Qed.
Lemma crop k n x j : located 846 j x 32 ->
 row_at cells 94 n=Some (assignment k 32 (VExprCond (node 72518)
   (CsrNormalEpc.high 2 x) (CsrNormalEpc.high 1 x))) ->
 word st k=if flag st 72518 then word st x/4*4 else word st x/2*2.
Proof.
 intros X R. exact (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux d st H _ _ _ _ _ _ _ _ _ _
   R ltac:(lia) (tap_bit d st H 72518 42 269 ltac:(vm_compute;auto))
   (high 2 x _ _ ltac:(lia) X) (high 1 x _ _ ltac:(lia) X))).
Qed.
Definition cut q:=if flag st 72518 then q/4*4 else q/2*2.
Lemma machine : ModeNextLegal.denied st true=false -> flag st 74196=true /\ word st 74219=cut (word st 232770).
Proof.
 intro D. change (negb (flag st 74209)=false) in D. apply negb_false_iff in D.
 pose proof (tap_bit d st H 74209 11 65 ltac:(vm_compute;auto)) as B. rewrite D in B.
 split.
 - exact (ReadRoute.bit_value _ _ _ _ (gate_or d st H 74196 831 151 74209 73448 _ _
    ltac:(vm_compute;reflexivity) B (tap_bit d st H 73448 830 870 ltac:(vm_compute;auto)))).
 - transitivity (word st 74157).
   + exact (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux d st H 74219 831 152 32 74209
      (node 74157) (node 73461) _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) B
      (PhysicalPc.get d st H 74157 32 94 943 ltac:(vm_compute;auto)) (PhysicalPc.get d st H 73461 32 830 871 ltac:(vm_compute;auto)))).
   + exact (crop 74157 943 232770 804 ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)).
Qed.
Lemma supervisor : ModeNextLegal.denied st false=false -> flag st 73407=true /\ word st 73425=cut (word st 232802).
Proof.
 intro D. change (flag st 73420=false) in D.
 pose proof (tap_bit d st H 73420 94 948 ltac:(vm_compute;auto)) as B. rewrite D in B.
 split.
 - pose proof (tap_bit d st H 7200 829 881 ltac:(vm_compute;auto)) as P.
   exact (ReadRoute.bit_value _ _ _ _ (ModeNextLegal.ite d st H 73407 830 390 73420 (node 7200) (RV.lit 1 1) false (flag st 7200) true
    ltac:(vm_compute;reflexivity) B P eq_refl)).
 - transitivity (word st 73348).
   + exact (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux d st H 73425 830 391 32 73420
      (node 7214) (node 73348) _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) B
      (PhysicalPc.get d st H 7214 32 829 882 ltac:(vm_compute;auto)) (PhysicalPc.get d st H 73348 32 94 942 ltac:(vm_compute;auto)))).
   + exact (crop 73348 942 232802 836 ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)).
Qed.
End Circuit.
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
Hypothesis K:x=0x30200073 \/ x=0x10200073.
Hypothesis R:RobFlags.kind old i=if x=?0x30200073 then 14 else 15.
Let P:=DutEdge.previous _ _ _ _ L.
Let Active:=proj2 (EdgeRetire.active_iff _ _ _ _ L) E.
Let Bound:=proj1 (Slots.on_trace _ _ _ _ L).
Lemma redirect:source st i nextpc=epc old x.
Proof.
 assert (C:RobFlags.kind old i=14 \/ RobFlags.kind old i=15).
 { rewrite R. destruct (x=?_);auto. }
 destruct (PipelineReturnHead.event _ _ _ _ i L Bound E C) as (B&F&_).
 fold old i in B,F. pose proof R as Ty. rewrite B in Ty.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 assert (M:TrapAgreement.mismatch old=false).
 { pose proof (ReadRoute.bit_value _ _ _ _ (TrapAgreement.exception d old H)) as X.
   rewrite (ReadRoute.bit_value _ _ _ _ (proj2 (CsrIrq.actual d old H))) in X.
   change (LdEnable.trap old=TrapCases.rob (RobFlags.kind old 0) (TrapPriority.pages old)
     (RobFlags.on old 0 12) (CsrIrq.taken old) (flag old 89879)) in X.
   unfold TrapAgreement.mismatch,TrapCases.conflict. unfold TrapCases.rob in X.
   rewrite T,Ty,F in X. rewrite Ty,F.
   destruct (x=?0x30200073), (CsrIrq.taken old), (TrapCases.pf (TrapPriority.pages old)), (RobFlags.on old 0 12);
    first [reflexivity|discriminate X]. }
 apply Z.eqb_eq in F. assert (Flush:word old 89879<>0) by lia.
 unfold st. rewrite (Capture.previous _ _ _ _ _ _ _ L nextpc_ff),
   (NpcTrace.on_trace _ _ _ _ i P Bound). fold old.
 unfold Npc.result,PhysicalPc.branch. rewrite (NpcRob.redirect d old H Flush),F.
 pose proof (Redirect.on_trace _ _ _ _ P M) as D. fold old in D. rewrite D.
 unfold Redirect.chosen,ModeEvent.mret,ModeEvent.sret,flag,epc. rewrite T,F,Ty.
 destruct (x=?0x30200073);reflexivity.
Qed.
Lemma reference : PhysicalPc.result st i=epc old x/quantum old*quantum old.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (DutEdge.at_edge _ _ _ _ L) as (p&Q&U).
 destruct (proj1 (orb_false_iff _ _) T) as [I Z].
 assert (IRQ:word st 208728=0).
 { apply (LdStep.zero d st H 208728 160 14 ltac:(vm_compute;auto)).
   rewrite (LdStep.irq d st H Active),<-(proj1 Arb). exact I. }
 assert (Trap:word st 99521=0).
 { apply (LdStep.zero d st H 99521 831 429 ltac:(vm_compute;auto)).
   rewrite <-(proj2 Arb I). exact Z. }
 pose proof (SeqFetch.decoded _ _ _ _ L Active IRQ Trap) as Dec.
 rewrite (SeqBranches.normal _ _ _ _ L Active IRQ Trap),(SeqTotal.normal _ _ _ _ L Active IRQ Trap) in Dec.
 pose proof (NpcNextStep.normal _ _ _ _ L Active Arb I Z) as Y.
 pose proof (NpcFetch.normal_fetch d st H Active IRQ Trap) as Accept.
 fold old st i in Dec,Y.
 transitivity (NpcNextStep.successor old st i).
 { rewrite <-Y. unfold PhysicalPc.result. unfold st.
   rewrite (Capture.previous _ _ _ _ _ _ _ L pc_ff). fold st old.
   unfold SeqTotal.successor. rewrite IRQ,Trap,Accept,Dec.
   destruct (SeqTotal.taken old st i);reflexivity. }
 pose proof (LoadFetch.fetch _ _ _ _ L Active) as V.
 pose proof (RdStep.accepted d st old H Active Arb I Z) as Acc.
 fold st i in V. rewrite Acc in V.
 assert (X:FetchLine.instruction old i=x).
 { unfold old. rewrite (Sequential.instruction _ _ _ _ i P Bound).
   exact (eq_sym (proj2 (PipelineWidth.instruction _ _ _ _ L N E))). }
 pose proof (FetchLine.previous _ _ _ _ i L Bound) as J. fold old st in J. rewrite J,X in V.
 assert (Len:flag st 72518=(bitSlice (word old 235483) 2 3=?0)).
 { assert (W:word st 232775=word old 235483) by exact (CsrPathMachineValue.captured p old st CsrPathMachineHeld.MISA Q U).
   rewrite (length d st H),W. reflexivity. }
 unfold NpcNextStep.successor,SeqTotal.taken,SeqTotal.redirect,NpcNextStep.target,epc,quantum.
 rewrite X. destruct K as [D|D];rewrite D in V |- *.
 - destruct (machine d st H (ModeNextLegal.legal d st H true Active IRQ Trap V)) as [A B].
   change ((if flag st 74196 then word st 74219 else (prior old i pc pc_in+4) mod 2^32)=
    word old 235484 / quantum old * quantum old).
   assert (W:word st 232770=word old 235484) by
    exact (CsrPathReadValue.captured p old st (CsrPathHeld.Trap CsrPathTrapHeld.MEPC) Q U).
   rewrite A,B. unfold cut,quantum. rewrite Len,W. destruct (bitSlice (word old 235483) 2 3=?0);reflexivity.
 - destruct (supervisor d st H (ModeNextLegal.legal d st H false Active IRQ Trap V)) as [A B].
   change ((if flag st 73407 then word st 73425 else (prior old i pc pc_in+4) mod 2^32)=
    word old 235476 / quantum old * quantum old).
   assert (W:word st 232802=word old 235476) by
    exact (CsrPathReadValue.captured p old st (CsrPathHeld.Trap CsrPathTrapHeld.SEPC) Q U).
   rewrite A,B. unfold cut,quantum. rewrite Len,W. destruct (bitSlice (word old 235483) 2 3=?0);reflexivity.
Qed.
Theorem next : PhysicalEvent.passes st 24 <-> aligned old x.
Proof.
 refine (iff_trans (PipelineIrqTarget.pc_exact _ _ _ _ L Active) _).
 change (source st i nextpc=PhysicalPc.result st i <-> aligned old x).
 rewrite redirect,reference. unfold aligned. rewrite Z.mod_eq by (unfold quantum;destruct (bitSlice (word old 235483) 2 3=?0);lia).
 rewrite (Z.mul_comm (quantum old)). lia.
Qed.
End Trace.
End PipelineReturnNext.
