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
 HumaDutCsrNormalStep HumaDutCsrNormalStatus HumaDutLoadDecode HumaDutModeEvent HumaDutStatusBits
 HumaDutCsrNormalBitMatch HumaDutPipelineStatusData HumaDutStatusOther HumaDutCsrPathBits HumaDutIrqBits
 HumaDutCsrPathMachine HumaDutCsrPathSupervisor HumaDutPipelineZicsrReadPending.
From Huma Require Import HumaDutPipelineZicsrRaw.
Module PipelineWideMasks.
Import PhysicalEvent CsrRoute.
Definition result:=PipelineZicsrRaw.result.
Definition ok33 old a :=
 (a=0x300 \/ a=0x100) ->
 TrapNextWrite.merge (a=?0x300) (word old 235490) (word old 323818) =
 PipelineStatusData.put (a=?0x300) (word old 235490) (result old).
Definition ok38 old a :=
 (a=0x304 \/ a=0x104) ->
 let m:=TrapNextIrq.mask (a=?0x304) (word old 235491) in
 Z.land (word old 323818) m=Z.land (result old) m.
Definition ok37 pins old a :=
 let y:=CsrNormalPort.result old in let z:=result old in
 let q:=word old 235487 in
 if a=?0x344 then
   Z.testbit y 1=Z.testbit z 1 /\ Z.testbit y 5=Z.testbit z 5 /\
   (if flag pins 6 then flag pins 5 else Z.testbit y 9)=Z.testbit z 9
 else ((a=0x144 /\ Z.testbit (word old 235491) 1=true) -> Z.testbit y 1=Z.testbit z 1) /\
   (flag pins 6=true -> flag pins 5=Z.testbit q 9).
Lemma masked q m x y:0<=m<2^32 ->
 (TrapNextIrq.put q m x=TrapNextIrq.put q m y <-> Z.land x m=Z.land y m).
Proof.
 intro M. split.
 - intro E. assert (R:forall a,0<=Z.land a m<2^32).
   { intro a. apply IrqSample.bound;[lia|rewrite Z.land_ones,Z.mod_small by lia;reflexivity]. }
   apply StatusBits.bounded;[apply R|apply R|]. intros i B.
   pose proof (f_equal (fun u=>Z.testbit u (Z.of_nat i)) E) as D. cbn beta in D.
   rewrite !CsrPathWrite.put_bit in D by lia. rewrite !Z.land_spec.
   destruct (Z.testbit m (Z.of_nat i));rewrite ?andb_true_r,?andb_false_r;auto.
 - intro E. unfold TrapNextIrq.put. rewrite !(PipelineZicsrEnable.masked _ m M),E. reflexivity.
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
Let a:=bitSlice x 20 32.
Hypothesis A:In a PipelineSeipKnownBus.addresses.
Hypothesis W:CsrPathRequest.write x=true.
Hypothesis Wide:bitSlice (word st 232775) 30 32=2.
Let Active:=StoreRetirement.active _ _ _ _ L E.
Let Terminal:terminal st i=true:=PipelineZicsrModify.terminal _ _ _ _ L E N T K A.
Let Accepted:=PipelineZicsrValue.accepted _ _ _ _ L E T Arb.
Let both:forall b,BankRef.enabled st b=(a=?b) /\ CsrReadonly.write old b=(a=?b):=PipelineZicsrRaw.both _ _ _ _ L E N T Arb K A W.
Let modify:CsrNormalData.modify st=result old:=PipelineZicsrRaw.modify _ _ _ _ L E N T Arb K A W Wide.
Lemma address:word st 216475=a /\ BankRef.asserted st=true /\ flag st 209125=true.
Proof.
 pose proof (proj1 (both a)) as V. rewrite Z.eqb_refl in V.
 unfold BankRef.enabled,LoadDecode.accepted in V. rewrite !andb_true_iff,Z.eqb_eq in V. tauto.
Qed.
Lemma idle: CsrNormalFinal.ret old=false /\ CsrNormalStatus.restore st=word st 232778.
Proof.
 split.
 - destruct (PipelineZicsrRead.single _ _ _ _ L E N T K A) as [_ [Ty _]].
   unfold CsrNormalFinal.ret,ModeEvent.mret,ModeEvent.sret. fold old in Ty. rewrite Ty,!andb_false_r. reflexivity.
 - pose proof (LoadFetch.fetch _ _ _ _ L Active) as F. rewrite Accepted in F.
   rewrite (FetchLine.previous _ _ _ _ _ L (proj1 (Slots.on_trace _ _ _ _ L))),
     (Sequential.instruction _ _ _ _ _ (DutEdge.previous _ _ _ _ L) (proj1 (Slots.on_trace _ _ _ _ L))) in F.
   destruct (PipelineZicsrRead.noreturn _ _ _ _ L E N K) as [R S0]. fold st in F.
   unfold CsrNormalStatus.restore. rewrite F,(proj2 (Z.eqb_neq _ _) (not_eq_sym R)),(proj2 (Z.eqb_neq _ _) (not_eq_sym S0)).
   reflexivity.
Qed.
Theorem status : (passes st 33 <-> ok33 old a) /\ (passes st 49 <-> ok33 old a).
Proof.
 pose proof (CsrAlias.aliases _ _ _ _ 33 49 L ltac:(left;reflexivity)) as Alias.
 change (passes st 33 <-> passes st 49) in Alias. rewrite <-Alias.
 enough (X:passes st 33 <-> ok33 old a) by exact (conj X X).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (Slots.on_trace _ _ _ _ L) as [Bound R].
 rewrite (CsrPrecise.exact_value d st H 33 bank33 i Active ltac:(lia) pin33 Bound (R _ (proj1 pin33))).
 destruct (CsrNormal.selectors d st old H Active Arb T) as [NoI NoT].
 destruct (CsrNormalStatus.reference d st H Active NoI NoT) as [_ Y].
 assert (S0:word st 100484=CsrNormalStatus.result st) by (unfold word at 1;rewrite Y;reflexivity).
 destruct (DutEdge.at_edge _ _ _ _ L) as [p [P V]].
 destruct (CsrNormalFinal.captured p old P st V T) as [Prev Next].
 unfold sampled. rewrite Terminal. change (word st 232791=word st 100484 <-> ok33 old a).
 rewrite S0,Next. unfold CsrNormalFinal.update,ok33.
 destruct address as (D&Z&U). destruct idle as [No Ret].
 pose proof (proj2 (both 0x300)) as M. pose proof (proj2 (both 0x100)) as S0'.
 assert (Hit:CsrNormalFinal.hit old=true <-> a=0x300 \/ a=0x100).
 { unfold CsrNormalFinal.hit,CsrNormalInject.writes. rewrite M,S0',orb_true_iff,!Z.eqb_eq. reflexivity. }
 destruct (CsrNormalFinal.hit old) eqn:G.
 - pose proof (gate_or p old P 57375 309 62 57281 57304 _ _ ltac:(vm_compute;reflexivity)
    (CsrNormalInject.gate p old P 57281 239 57280 942 0x300 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia))
    (CsrNormalInject.gate p old P 57304 250 57303 953 0x100 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia))) as B.
   rewrite (StatusShadow.command p old P (eq_trans (ReadRoute.bit_value _ _ _ _ B) G)),M.
   assert (Addr:word st 216475=(if a=?0x300 then 0x300 else 0x100)).
   { rewrite D. destruct (proj1 Hit eq_refl) as [Q|Q];rewrite Q;reflexivity. }
   unfold CsrNormalStatus.result. rewrite U,(PipelineStatusData.value d st H _ Addr Z),Prev,modify. tauto.
 - assert (Bad:a<>0x300 /\ a<>0x100) by (split;intro F;assert (a=0x300 \/ a=0x100) by auto;apply Hit in H0;discriminate).
   rewrite No,(StatusOther.outside d st H ltac:(rewrite D;exact (proj1 Bad)) ltac:(rewrite D;exact (proj2 Bad))),Ret,U,Prev.
   tauto.
Qed.
Theorem enable : (passes st 38 <-> ok38 old a) /\ (passes st 50 <-> ok38 old a).
Proof.
 pose proof (CsrAlias.aliases _ _ _ _ 38 50 L ltac:(right;left;reflexivity)) as Alias.
 change (passes st 38 <-> passes st 50) in Alias. rewrite <-Alias.
 enough (X:passes st 38 <-> ok38 old a) by exact (conj X X).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (Slots.on_trace _ _ _ _ L) as [Bound R].
 rewrite (CsrPrecise.exact_value d st H 38 bank38 i Active ltac:(lia) pin38 Bound (R _ (proj1 pin38))).
 destruct (CsrNormalAlias.reference38 d st H Active) as [_ Y].
 assert (S0:word st 100508=CsrNormalAlias.value38 st) by (unfold word at 1;rewrite Y;reflexivity).
 destruct (DutEdge.at_edge _ _ _ _ L) as [p [P V]].
 pose proof (CsrNormalInject.captured38 p old P st V) as Next.
 destruct (IrqSample.captured _ _ _ _ L) as (_&_&C&C'). fold old st in C,C'.
 unfold sampled. rewrite Terminal. change (word st 232786=word st 100508 <-> ok38 old a).
 rewrite Next,S0. unfold CsrNormalAlias.value38,CsrNormalInject.mie,CsrNormalInject.writes,ok38.
 destruct (both 0x304) as [U B]. destruct (both 0x104) as [U' B'].
 destruct (TrapNextIrq.gates p old P) as (G&J&_). unfold TrapNextIrq.mw,TrapNextIrq.sw in G,J.
 rewrite U,U',B,B'. rewrite B in G. rewrite B' in J.
 destruct (Z.eqb_spec a 0x304) as [M|M].
 - rewrite M in J |- *. cbn [Z.eqb Pos.eqb orb].
   pose proof (CsrWrite.same _ _ _ _ (TrapNextIrq.merged_value p old P true G J)) as F.
   unfold TrapNextIrq.mask,TrapNextIrq.payload,TrapNextIrq.mie in F.
   assert (Mask:Z.land (word old 235486) 0xaaa=word old 235486)
     by exact (CsrPathMachineMask.clean _ _ _ _ CsrPathMachineHeld.MIE (DutEdge.previous _ _ _ _ L) (CsrPathCommit.positive _ _ _ _ L E) I).
   rewrite (PipelineZicsrMie.value d st H _ (eq_trans C (eq_sym Mask))),F,modify,
     (PipelineZicsrEnable.replace_mie _ _ Mask). unfold TrapNextIrq.mask. tauto.
 - destruct (Z.eqb_spec a 0x104) as [Q|Q].
   + pose proof (CsrWrite.same _ _ _ _ (TrapNextIrq.merged_value p old P false G J)) as F.
     unfold TrapNextIrq.payload,TrapNextIrq.mie,TrapNextIrq.mid in F.
     cbn [orb]. rewrite (PipelineZicsrSie.value d st H),F,modify.
     unfold PipelineZicsrSie.mask. rewrite C,C'.
     pose proof (IrqSample.bound (word old 235491) 0x222 32 ltac:(lia) eq_refl) as Z.
     unfold TrapNextIrq.mask. rewrite <- (PipelineZicsrEnable.replace_sie _ _ _ Z),masked by exact Z.
     tauto.
   + cbn [orb]. rewrite C. tauto.
Qed.
Theorem pending : (passes st 37 <-> ok37 (env j) old a) /\ (passes st 51 <-> ok37 (env j) old a).
Proof.
 pose proof (CsrPathZicsr.aliases _ _ _ _ L Active) as [F G].
 pose proof (CsrPathZicsr.compare _ _ _ _ L Terminal) as V.
 pose proof (proj1 (IrqSample.captured _ _ _ _ L)) as C. fold old st i in F,G,V,C.
 rewrite F,G,V. assert (Dup:forall X:Prop,X -> X /\ X) by auto. apply Dup.
 clear F G V.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (both 0x344) as [U B];destruct (both 0x144) as [U' B'].
 unfold CsrNormalAlias.value37,CsrPathWrite.pending,CsrPathWrite.machine,CsrPathWrite.supervisor,ok37.
 rewrite U,U',B,B'.
 destruct (Z.eqb_spec a 0x344) as [M|M].
 { rewrite M;cbn [Z.eqb Pos.eqb orb];
   rewrite (CsrPathMachine.value d st H _ C),modify,PipelineZicsrReadPending.compare,
      !CsrPathWrite.put_bit by lia;reflexivity. } 
 destruct (Z.eqb_spec a 0x144) as [Q|Q].
 2:{ cbn [orb]; rewrite C,PipelineZicsrReadPending.compare;
   destruct (flag (env j) 6);intuition discriminate. }
 pose proof (proj2 (proj2 (proj2 (IrqSample.captured _ _ _ _ L)))) as C'. fold old st in C'.
 cbn [orb];rewrite (CsrPathSupervisor.value d st H),modify,C.
 unfold CsrNormalInject.packed,IrqBits.piece,CsrPathSupervisor.mask,CsrPathWrite.mask,CsrPathWrite.deleg.
 change (parts (parts 0 (IrqBits.grp (Z.b2z ?c)) 22 4) (parts (IrqBits.grp (Z.b2z ?b)) (parts (Z.b2z ?u) 0 1 1) 4 2) 26 6) with (CsrPathBits.triple u b c).
 rewrite C',CsrPathBits.alias,CsrPathBits.unique,!CsrPathWrite.put_bit by lia.
 destruct (Z.testbit (word old 235491) 1), (flag (env j) 6);
   cbn [Z.testbit Z.shiftr Z.odd];intuition discriminate.
Qed.
End Trace.
End PipelineWideMasks.
