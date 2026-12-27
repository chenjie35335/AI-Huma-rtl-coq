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

From Huma Require Import HumaDutPipelineZicsrLink HumaDutPipelineZicsrPrior HumaDutCsrPathSource HumaDutCsrNormalData HumaDutCsrNormalAligned.
From Huma Require Import HumaDutPipelineZicsrModify HumaDutStatusBits HumaDutIrqPack
 HumaDutCsrNormalReadDut HumaDutBankDut HumaDutCsrPathMachineValue HumaDutCsrPathMachineHeld
 HumaDutCsrPathPermit HumaDutCsrPathMachineTail.
Module PipelineZicsrVector.
Import StatusBits CsrCommands BankRef BankPins CsrPathMachineHeld CsrNormalData.
Local Open Scope Z_scope.
Definition keep := join 32 2 (RV.lit 30 0) (join 2 1 (slice 232780 1 1) (RV.lit 1 0)).
Definition kept x := parts 0 (parts (field x 1 1) 0 1 1) 30 2.
Definition wrote k := join 32 2 (slice k 2 30) (join 2 1 (RV.lit 1 0) (slice k 0 1)).
Definition bits x := parts (field x 2 30) (parts 0 (field x 0 1) 1 1) 30 2.
Definition immediate := join 32 2 (join 30 3 (RV.lit 27 0) (tap_expr 3 (Tap 210259 5 (Some 2) 427 708)))
  (join 2 1 (RV.lit 1 0) (tap_expr 1 (Tap 210259 5 (Some 0) 427 708))).
Definition masked q x := Z.lor (kept q) (bits x).
Lemma pick q x b: 0<=b<32 ->
 Z.testbit (masked q x) b = if b=?1 then Z.testbit q b else Z.testbit x b.
Proof.
 intros B. unfold masked,kept,bits. rewrite Z.lor_spec,(part_bit _ _ 30 2 b B ltac:(lia)),(part_bit _ _ 30 2 b B ltac:(lia)).
 destruct (Z.ltb_spec b 2).
 - rewrite !part_bit by lia. destruct (Z.ltb_spec b 1).
   + assert (b=0) by lia. subst. rewrite field_bit by lia. reflexivity.
   + assert (b=1) by lia. subst. rewrite field_bit by lia. now rewrite Z.bits_0,orb_false_r.
 - rewrite field_bit by lia. rewrite Z.bits_0,orb_false_l. replace (b-2+2) with b by lia.
   rewrite (proj2 (Z.eqb_neq b 1) ltac:(lia)). reflexivity.
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (Select.good d st 32).
Lemma held : G keep (kept (word st 232780)).
Proof.
 split; [apply (bound _ _ 30 2);lia|].
 refine (join_value d st 30 2 _ _ _ _ ltac:(lia) ltac:(lia) _ _);[reflexivity|].
 refine (join_value d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) _ _);[|reflexivity].
 exact (proj2 (slice_good d st H 232780 1 1 846 814 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(lia))).
Qed.
Lemma data k p n : located p n k 32 -> G (wrote k) (bits (word st k)).
Proof.
 intro E. split;[apply (bound _ _ 30 2);lia|].
 refine (join_value d st 30 2 _ _ _ _ ltac:(lia) ltac:(lia) _ _).
 { exact (proj2 (slice_good d st H k 2 30 p n E ltac:(lia) ltac:(lia) ltac:(lia))). }
 refine (join_value d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) _ _);[reflexivity|].
 exact (proj2 (slice_good d st H k 0 1 p n E ltac:(lia) ltac:(lia) ltac:(lia))).
Qed.
Lemma literal : G immediate (bits (imm st)).
Proof.
 pose proof (good_tap _ _ H 5 (Tap 210259 5 None 427 708) ltac:(lia) ltac:(split;[vm_compute;auto|cbn [offset size];try exact I;lia])) as Q.
 assert (R:0<=word st 210259<32) by exact (proj1 Q).
 split;[apply (bound _ _ 30 2);lia|].
 unfold bits,imm. replace (field (word st 210259) 2 30) with (parts 0 (field (word st 210259) 2 3) 27 3)
  by (clear -R;generalize R;generalize (word st 210259);intros n B;assert (A:n=Z.of_nat (Z.to_nat n)) by lia;rewrite A;generalize (Z.to_nat n) A; intros i T;do 32 (destruct i;[reflexivity|]);lia).
 refine (join_value d st 30 2 _ _ _ _ ltac:(lia) ltac:(lia) _ _).
 - refine (join_value d st 27 3 _ _ _ _ ltac:(lia) ltac:(lia) _ _);[reflexivity|].
   exact (proj2 (good_tap _ _ H 3 (Tap 210259 5 (Some 2) 427 708) ltac:(lia) ltac:(split;[vm_compute;auto|cbn [offset size];try exact I;lia]))).
 - refine (join_value d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) _ _);[reflexivity|].
   exact (proj2 (good_tap _ _ H 1 (Tap 210259 5 (Some 0) 427 708) ltac:(lia) ltac:(split;[vm_compute;auto|cbn [offset size];try exact I;lia]))).
Qed.
Lemma port k p n a x : G a (bits x) ->
 row_at cells p n = Some (assignment k 32 (VExprBinOp VBinBOr keep a)) ->
 word st k=masked (word st 232780) x.
Proof.
 intros A T. exact (CsrWrite.same _ _ _ _ (wiring32 d st H k p n _ _ (set_bits d st _ _ _ _ held A) T)).
Qed.
Lemma mtvec_data : candidate st (operands csr35) = masked (word st 232780) (modify st).
Proof.
 pose proof (port 80794 826 320 _ _ (data 215200 826 228 ltac:(vm_compute;auto)) ltac:(vm_compute;reflexivity)) as X0.
 pose proof (port 80905 826 448 _ _ (data 72787 826 312 ltac:(vm_compute;auto)) ltac:(vm_compute;reflexivity)) as X1.
 pose proof (port 80880 826 576 _ _ (data 72736 826 441 ltac:(vm_compute;auto)) ltac:(vm_compute;reflexivity)) as X2.
 pose proof (port 80854 431 451 _ _ literal ltac:(vm_compute;reflexivity)) as X3.
 pose proof (port 80827 820 513 _ _ (data 72652 820 347 ltac:(vm_compute;auto)) ltac:(vm_compute;reflexivity)) as X4.
 pose proof (port 80819 820 502 _ _ (data 72602 820 346 ltac:(vm_compute;auto)) ltac:(vm_compute;reflexivity)) as X5.
 destruct (CsrNormalData.form d st H) as (A&B&C&D).
 unfold modify. rewrite <-A,<-B,<-C,<-D.
 unfold candidate,csr35. cbn [atp nth BankRef.data id operands]. unfold arg,imm.
 destruct (clears_i st);[exact X5|].
 destruct (modifies st 24691);[exact X4|].
 destruct (writes_i st);[exact X3|].
 destruct (modifies st 12403);[exact X2|].
 destruct (modifies st 8307);[exact X1|exact X0].
Qed.
End Circuit.
Import CsrNormalAligned CsrNormalPort.
Lemma same_bit old st b : ctrl old=mode st -> operand old=selected st ->
 (mode st<>1 -> Z.testbit (read_csr old) b=Z.testbit (prior st) b) ->
 Z.testbit (CsrNormalPort.result old) b=Z.testbit (modify st) b.
Proof.
 intros M V R. unfold CsrNormalPort.result. rewrite M,V.
 unfold mode,selected,modify in *. destruct (clears_i st);
 [cbn [Z.eqb Pos.eqb orb];rewrite Z.land_comm,!Z.land_spec,R by discriminate;reflexivity|].
 destruct (modifies st 24691);
 [cbn [Z.eqb Pos.eqb orb];rewrite Z.lor_comm,!Z.lor_spec,R by discriminate;reflexivity|].
 destruct (writes_i st);[reflexivity|].
 destruct (modifies st 12403);
 [cbn [Z.eqb Pos.eqb orb];rewrite Z.land_comm,!Z.land_spec,R by discriminate;reflexivity|].
 destruct (modifies st 8307);[cbn [Z.eqb Pos.eqb orb];rewrite Z.lor_comm,!Z.lor_spec,R by discriminate;reflexivity|reflexivity].
Qed.
Lemma mask b : 0<=b<32 -> b<>1 -> Z.testbit 4294967293 b=true.
Proof.
 intros B C. assert (F:b=Z.of_nat (Z.to_nat b)) by lia. rewrite F. generalize (Z.to_nat b) F.
 intros n X. do 32 (destruct n;[reflexivity || (cbn in X;lia)|]);lia.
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


Hypothesis W:CsrPathRequest.write x=true.
Hypothesis Width:CsrNormalImmediate.command x<>1 -> CsrNormalReadResult.rv32 st.
Let Opr:=PipelineZicsrGrant.operands _ _ _ _ L E N T K A W Width.
Let M:=fun _:CsrIrq.taken old=false => proj1 (PipelineWidth.instruction _ _ _ _ L N E).
Let Active:=StoreRetirement.active _ _ _ _ L E.
Hypothesis D:bitSlice x 20 32=0x305.
Lemma previous:word st 232780=word old 235475.
Proof.
 destruct (DutEdge.at_edge _ _ _ _ L) as [p [P V]].
 exact (CsrPathMachineValue.captured _ _ _ MTVec P V).
Qed.
Lemma prior_bit b: 0<=b<32 -> b<>1 -> mode st<>1 ->
 Z.testbit (read_csr old) b=Z.testbit (prior st) b.
Proof.
 intros B C R.
 destruct (PipelineZicsrWrite.address _ _ _ _ L E N T Arb K A W Opr) as [Y Z].
 fold st old i x in Y,Z. rewrite D in Y,Z.
 destruct (Frame.at_edge _ _ _ _ L) as [p P].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 pose proof (proj1 (CsrPathPermit.gates p st P)) as Gate. rewrite Y in Gate.
 pose proof (CsrPathMachineValue.actual p st P MTVec (PipelineZicsrModify.width _ _ _ _ L E N T Arb K A W Width R) Gate Y) as U.
 change (prior st=Z.land (word st 232780) 4294967293) in U.
 pose proof (CsrNormalReadDut.bus d old H) as X.
 rewrite Z in X. cbn [Z.eqb Pos.eqb] in X. rewrite ?Z.lor_0_l,?Z.lor_0_r in X.
 rewrite X,U,previous,Z.land_spec,(mask _ B C),andb_true_r. reflexivity.
Qed.
Lemma matched b: 0<=b<32 -> b<>1 ->
 Z.testbit (word old 323818) b=Z.testbit (modify st) b.
Proof.
 intros B C. destruct (PipelineZicsrModify.both _ _ _ _ L E N T Arb K A W Width 0x305) as [V U].
 fold old i st x in V,U. rewrite D,Z.eqb_refl in V,U.
 pose proof (PipelineZicsrLink.linked _ _ _ _ L E N T K A W Width) as Link.
 pose proof (CsrPathSource.correspondence _ _ _ _ L E Arb M _ U V Link) as Q.
 destruct (CsrPathZicsr.operands _ _ _ _ L Active Arb M Q _ U V) as [Y Z].
 unfold old. rewrite (CsrNormalPort.edge _ _ _ _ (DutEdge.previous _ _ _ _ L)).
 exact (same_bit _ _ _ Y Z (prior_bit _ B C)).
Qed.
Theorem mtvec :
 PhysicalEvent.passes st 35 <-> Z.testbit (word old 323818) 1 = Z.testbit (word old 235475) 1.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (DutEdge.at_edge _ _ _ _ L) as [p [P V]].
 destruct (Slots.on_trace _ _ _ _ L) as [Bound R].
 rewrite (CsrPrecise.exact_value d st H 35 bank35 i Active ltac:(lia) pin35 Bound (R _ (proj1 pin35))).
 destruct (PipelineZicsrModify.both _ _ _ _ L E N T Arb K A W Width 0x305) as [F U].
 fold old i st x in F,U. rewrite D,Z.eqb_refl in F,U.
 pose proof (BankDut.dut35 p old st P V) as Dut.
 pose proof (ref35 d st H Active) as Ref.
 unfold spec_value in Ref.
 change (Select.good d st 32 (node 100512) (if enabled st 0x305 then candidate st (operands csr35) else word st 232780)) in Ref.
 rewrite F,(mtvec_data d st H),previous in Ref.
 change (word st 232793=if CsrReadonly.write old 0x305 then word old 323818 else word st 232780) in Dut.
 rewrite U in Dut.
 change ((if CsrRoute.terminal st i then word st 232793 else word st 232780)=word st 100512 <-> Z.testbit (word old 323818) 1 = Z.testbit (word old 235475) 1).
 rewrite Dut,(CsrWrite.same _ _ _ _ Ref).
 assert (Tr:CsrRoute.terminal st i=true) by exact (PipelineZicsrModify.terminal _ _ _ _ L E N T K A).
 rewrite Tr. split.
 - intros Y. rewrite Y,pick by lia. reflexivity.
 - intros X. apply StatusBits.bounded.
   + exact (proj1 (PhysicalPc.get p old P 323818 32 198 9 ltac:(vm_compute;auto))).
   + exact (proj1 Ref).
   + intros n B. rewrite pick by lia. destruct (Z.eqb_spec (Z.of_nat n) 1) as [Y|Y].
     * rewrite Y. exact X.
     * apply matched;lia.
Qed.
End Trace.


End PipelineZicsrVector.
