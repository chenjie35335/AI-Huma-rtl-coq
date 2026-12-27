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
From Huma Require Import HumaDutPipelineZicsrSideIrq HumaDutPipelineZicsrGrant
 HumaDutCsrPathPacket HumaDutCsrNormalPort HumaDutCsrPathWrite.

From Huma Require Import HumaDutPipelineZicsrModify HumaDutPipelineZicsrSie HumaDutPipelineZicsrMie HumaDutPipelineZicsrPending
 HumaDutCsrPathMachineMask HumaDutCsrPathMachineHeld HumaDutCsrNormalAlias HumaDutCsrNormalData
 HumaDutIrqCapture HumaDutTrapNextIrq HumaCsrChecker.
From Huma Require Import HumaDutPipelineZicsrEnable HumaDutStatusShadow HumaDutTrapNextWrite
 HumaDutCsrNormalStep HumaDutCsrNormalStatus HumaDutLoadDecode HumaDutModeEvent HumaDutStatusBits.
Module PipelineStaleMasks.
Import PhysicalEvent CsrRoute.
(* A stranded command is harmless exactly when it changes no enabled bits. *)
Definition ok33 old := CsrNormalFinal.hit old=true ->
 StatusRoute.same_bits old (CsrReadonly.write old 0x300).
Definition ok38 old := CsrNormalInject.writes old 0x304 0x104=true ->
 let mask:=TrapNextIrq.mask (TrapNextIrq.mw old) (word old 235491) in
 Z.land (word old 235486) mask=Z.land (word old 323818) mask.
Lemma unchanged q m x : 0<=q<2^32 -> 0<=m<2^32 ->
 (TrapNextIrq.put q m x=q <-> Z.land q m=Z.land x m).
Proof.
 intros Q M.
 assert (R:forall a b,0<=b<2^32 -> 0<=Z.land a b<2^32).
 { intros a b B. apply IrqSample.bound;[lia|rewrite Z.land_ones,Z.mod_small by lia;reflexivity]. }
 unfold TrapNextIrq.put. rewrite !PipelineZicsrEnable.masked by (unfold inv32;lia).
 split;intro E.
 - apply StatusBits.bounded;[apply R;lia|apply R;lia|]. intros i B.
   pose proof (f_equal (fun y=>Z.testbit y (Z.of_nat i)) E) as C. cbn beta in C.
   rewrite Z.lor_spec,!Z.land_spec,inv_bit in C by lia. rewrite !Z.land_spec.
   destruct (Z.testbit m (Z.of_nat i));rewrite ?andb_true_r,?andb_false_r in *;cbn [negb] in *;
     rewrite ?andb_false_r,?orb_false_l in *;auto.
 - rewrite <-E,<-Z.land_lor_distr_r.
   assert (U:Z.lor (inv32 m) m=Z.ones 32).
   { apply StatusBits.bounded.
     - apply (HumaStoreChecker.bitwise_bounded Z.lor orb _ _ 32 Z.lor_spec eq_refl ltac:(lia));unfold inv32;lia.
     - change (0<=4294967295<2^32). lia.
     - intros i B. rewrite Z.lor_spec,inv_bit,Z.ones_spec_low by lia.
       destruct (Z.testbit m (Z.of_nat i));reflexivity. }
   rewrite U,Z.land_ones,Z.mod_small by lia. reflexivity.
Qed.
Lemma status_write d old : observed d old -> CsrNormalFinal.ret old=false ->
 (CsrNormalFinal.update old=word old 235490 <-> ok33 old).
Proof.
 intros H R. unfold CsrNormalFinal.update,ok33. rewrite R.
 destruct (CsrNormalFinal.hit old) eqn:G;[|intuition discriminate].
 pose proof (gate_or d old H 57375 309 62 57281 57304 _ _ ltac:(vm_compute;reflexivity)
    (CsrNormalInject.gate d old H 57281 239 57280 942 0x300 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia))
    (CsrNormalInject.gate d old H 57304 250 57303 953 0x100 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia))) as B.
 rewrite (StatusShadow.command d old H (eq_trans (ReadRoute.bit_value _ _ _ _ B) G)).
 unfold StatusRoute.same_bits.
 pose proof (proj1 (PhysicalPc.get d old H 235490 32 848 849 ltac:(vm_compute;auto))) as Q.
 set (m:=CsrReadonly.write old 0x300).
 pose proof (unchanged _ (TrapNextWrite.mask_val m) (word old 323818) Q
   ltac:(destruct m;vm_compute;split;discriminate || reflexivity)) as Y.
 change (TrapNextWrite.merge m (word old 235490) (word old 323818)=word old 235490 <->
   Z.land (word old 235490) (TrapNextWrite.mask_val m)=Z.land (word old 323818) (TrapNextWrite.mask_val m)) in Y.
 rewrite Y. tauto.
Qed.
Lemma enable_write d old : observed d old ->
 (CsrNormalInject.mie old=word old 235486 <-> ok38 old).
Proof.
 intro H. unfold CsrNormalInject.mie,ok38.
 destruct (CsrNormalInject.writes old 0x304 0x104) eqn:G;[|intuition discriminate].
 destruct (TrapNextIrq.gates d old H) as (B&C&_).
 assert (D:TrapNextIrq.sw old=negb (TrapNextIrq.mw old)).
 { unfold TrapNextIrq.sw,TrapNextIrq.mw. unfold CsrNormalInject.writes in G.
   destruct (CsrReadonly.write old 0x304) eqn:M;[|exact G].
   unfold CsrReadonly.write in M |- *. rewrite andb_true_iff,Z.eqb_eq in M. rewrite (proj2 M), andb_false_r. reflexivity. }
 rewrite D in C.
 rewrite (CsrWrite.same _ _ _ _ (TrapNextIrq.merged_value d old H _ B C)).
 pose proof (proj1 (PhysicalPc.get d old H 235486 32 848 845 ltac:(vm_compute;auto))) as Q.
 unfold TrapNextIrq.mie,TrapNextIrq.payload,TrapNextIrq.mid.
 rewrite unchanged;[tauto|exact Q|]. unfold TrapNextIrq.mask.
 destruct (TrapNextIrq.mw old);[lia|apply IrqSample.bound;[lia|reflexivity]].
Qed.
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
Hypothesis W:CsrPathRequest.write x=false.
Let Active:=StoreRetirement.active _ _ _ _ L E.
Let Terminal:terminal st i=true:=PipelineZicsrModify.terminal _ _ _ _ L E N T K A.
Let Accepted:=PipelineZicsrValue.accepted _ _ _ _ L E T Arb.
Lemma fetch : word st 209152=x.
Proof.
 pose proof (LoadFetch.fetch _ _ _ _ L Active) as F. rewrite Accepted in F. fold st in F.
 rewrite F. unfold st,i. rewrite (FetchLine.previous _ _ _ _ _ L (proj1 (Slots.on_trace _ _ _ _ L))),
     (Sequential.instruction _ _ _ _ _ (DutEdge.previous _ _ _ _ L) (proj1 (Slots.on_trace _ _ _ _ L))).
 symmetry. exact (PipelineZicsrRead.source _ _ _ _ L E N).
Qed.
Lemma quiet : CsrCommands.quiet st.
Proof.
 refine (BankRead.quiet_fetch _ _ _ _ L Active _ Accepted).
 intro H. pose proof (LoadFetch.fetch _ _ _ _ L Active) as F. rewrite H in F.
 unfold lane. rewrite <-F. fold st. rewrite fetch. exact (PipelineSeipOff.nonwrite _ W).
Qed.
Lemma idle_status : CsrNormalStatus.result st=word st 232778.
Proof.
 destruct quiet as (R1&R2&R3&R4&R5&R6).
 destruct (PipelineZicsrRead.noreturn _ _ _ _ L E N K) as [R S0].
 pose proof (PipelineZicsrRead.source _ _ _ _ L E N) as X. fold i x in X. fold i in R,S0.
 unfold CsrNormalStatus.result,CsrNormalStatus.candidate,CsrNormalStatus.restore.
 rewrite R1,R2,R3,R4,R5,R6,fetch,X.
 rewrite (proj2 (Z.eqb_neq _ _) (not_eq_sym R)),(proj2 (Z.eqb_neq _ _) (not_eq_sym S0)).
 destruct (flag st 209125);reflexivity.
Qed.
Theorem status : (passes st 33 <-> ok33 old) /\ (passes st 49 <-> ok33 old).
Proof.
 pose proof (CsrAlias.aliases _ _ _ _ 33 49 L ltac:(left;reflexivity)) as Alias.
 change (passes st 33 <-> passes st 49) in Alias. rewrite <-Alias.
 enough (X:passes st 33 <-> ok33 old) by exact (conj X X).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (Slots.on_trace _ _ _ _ L) as [Bound R].
 rewrite (CsrPrecise.exact_value d st H 33 bank33 i Active ltac:(lia) pin33 Bound (R _ (proj1 pin33))).
 destruct (CsrNormal.selectors d st old H Active Arb T) as [NoI NoT].
 destruct (CsrNormalStatus.reference d st H Active NoI NoT) as [_ Y].
 assert (S0:word st 100484=CsrNormalStatus.result st) by (unfold word at 1;rewrite Y;reflexivity).
 destruct (DutEdge.at_edge _ _ _ _ L) as [p [P V]].
 destruct (CsrNormalFinal.captured p old P st V T) as [Prev Next].
 unfold sampled. rewrite Terminal.
 change (word st 232791=word st 100484 <-> ok33 old).
 rewrite S0,idle_status,Prev,Next. apply (status_write p old P).
 destruct (PipelineZicsrRead.single _ _ _ _ L E N T K A) as [_ [Ty _]].
 unfold CsrNormalFinal.ret,ModeEvent.mret,ModeEvent.sret. fold old in Ty. rewrite Ty,!andb_false_r. reflexivity.
Qed.
Theorem enable : (passes st 38 <-> ok38 old) /\ (passes st 50 <-> ok38 old).
Proof.
 pose proof (CsrAlias.aliases _ _ _ _ 38 50 L ltac:(right;left;reflexivity)) as Alias.
 change (passes st 38 <-> passes st 50) in Alias. rewrite <-Alias.
 enough (X:passes st 38 <-> ok38 old) by exact (conj X X).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (Slots.on_trace _ _ _ _ L) as [Bound R].
 rewrite (CsrPrecise.exact_value d st H 38 bank38 i Active ltac:(lia) pin38 Bound (R _ (proj1 pin38))).
 destruct (CsrNormalAlias.reference38 d st H Active) as [_ Y].
 assert (S0:word st 100508=CsrNormalAlias.value38 st) by (unfold word at 1;rewrite Y;reflexivity).
 destruct (DutEdge.at_edge _ _ _ _ L) as [p [P V]].
 pose proof (CsrNormalInject.captured38 p old P st V) as Next.
 destruct (IrqSample.captured _ _ _ _ L) as (_&_&Prev&_). fold old st in Prev.
 unfold sampled. rewrite Terminal. change (word st 232786=word st 100508 <-> ok38 old).
 rewrite Next,S0. unfold CsrNormalAlias.value38.
 rewrite !(BankRead.off st _ (fun _=>quiet)),Prev. exact (enable_write p old P).
Qed.
End Trace.
End PipelineStaleMasks.
