From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutExAlu HumaDutExMulProducer HumaDutExMulRetire
 HumaDutStatusBits HumaDutArbHistory HumaDutGprData HumaDutFetchLine HumaDutCsrEvent.
From Huma Require Import HumaDutExAluEnable HumaDutExAluIssue HumaDutExAluGpr HumaDutExMulPermit
 HumaDutExMulDispatch HumaDutExMulIssue HumaDutExMulMask HumaDutExAluPath3 HumaDutExAluExecute3.
From Huma Require Import HumaDutExAluDispatch0 HumaDutExAluDispatch1 HumaDutExAluDispatch2 HumaDutExAluDispatch3
 HumaDutExMulWinner HumaDutExMulResult HumaDutExMulCapture HumaDutCapture HumaDutStqWrite HumaDutArbKill HumaDutCsrIrq HumaDutExDiv HumaDutExDivWin HumaDutExMul HumaDutStqFastTypeQBHeldSlice HumaDutStqFastTypeQBHeldBusy HumaDutStqFastTypeQBHeldEnable.
Module StqFastTypeQBHeldPins.
Import ExMulMask ExMulCapture ExMulDispatch StatusBits.

Import StqFastTypeQBHeldSlice StqFastTypeQBHeldBusy StqFastTypeQBHeldEnable.
Definition registered st after x :=
 word after (x+1)=word st (x+1) /\ word after (x+21)=word st (x+21) /\
 word after (x+23)=word st (x+23) /\ word after (x+9)=word st (x+9) /\
 word after (x+13)=word st (x+13) /\ word after (x+15)=word st (x+15) /\
 word after (x+10)=word st (x+10) /\ word after (x+22)=word st (x+22) /\
 word after (x+20)=word st (x+20) /\ word after x=word st x.
Lemma register st after p t f q e x : PrfEdge.timing st after -> checked p ->
 ExMulIssue.chosen (pack p) q f t -> ExAluIssue.valid p e -> flag st (id q)=false ->
 found t 184 7 (id (dest p)) /\ id (dest p)=x+1 ->
 found t 152 32 (id (src1 p)) /\ id (src1 p)=x+21 ->
 found t 120 32 (id (src2 p)) /\ id (src2 p)=x+23 ->
 found t 102 3 (id (func p)) /\ id (func p)=x+9 ->
 found t 105 1 (id (isword p)) /\ id (isword p)=x+13 ->
 found t 0 5 (id (ExAluIssue.opkind e)) /\ id (ExAluIssue.opkind e)=x+15 ->
 found t 95 7 (id (ExAluIssue.funct e)) /\ id (ExAluIssue.funct e)=x+10 ->
 found t 106 1 (id (ExAluIssue.imm e)) /\ id (ExAluIssue.imm e)=x+22 ->
 found t 107 1 (id (ExAluIssue.pcsel e)) /\ id (ExAluIssue.pcsel e)=x+20 ->
 found t 109 1 (id (ExAluIssue.enable e)) /\ id (ExAluIssue.enable e)=x+0 ->
 registered st after x.
Proof.
 intros T K Y E N. pose proof (latched _ _ _ _ _ _ T K Y N) as U.
 destruct K as (_&_&_&A0&A1&A2&A3&A4). destruct E as (A5&A6&A7&A8&A9).
 intros [P0 Q0]. pose proof (U (dest p) 184 7 ltac:(split;[exact P0|];split;[right;lia|];split;[discriminate|exact A0])) as E0.
 rewrite Q0 in E0.
 intros [P1 Q1]. pose proof (U (src1 p) 152 32 ltac:(split;[exact P1|];split;[right;lia|];split;[discriminate|exact A1])) as E1.
 rewrite Q1 in E1.
 intros [P2 Q2]. pose proof (U (src2 p) 120 32 ltac:(split;[exact P2|];split;[right;lia|];split;[discriminate|exact A2])) as E2.
 rewrite Q2 in E2.
 intros [P3 Q3]. pose proof (U (func p) 102 3 ltac:(split;[exact P3|];split;[right;lia|];split;[discriminate|exact A3])) as E3.
 rewrite Q3 in E3.
 intros [P4 Q4]. pose proof (U (isword p) 105 1 ltac:(split;[exact P4|];split;[right;lia|];split;[discriminate|exact A4])) as E4.
 rewrite Q4 in E4.
 intros [P5 Q5]. pose proof (U (ExAluIssue.opkind e) 0 5 ltac:(split;[exact P5|];split;[left;split;reflexivity|];split;[discriminate|exact A5])) as E5.
 rewrite Q5 in E5.
 intros [P6 Q6]. pose proof (U (ExAluIssue.funct e) 95 7 ltac:(split;[exact P6|];split;[right;lia|];split;[discriminate|exact A6])) as E6.
 rewrite Q6 in E6.
 intros [P7 Q7]. pose proof (U (ExAluIssue.imm e) 106 1 ltac:(split;[exact P7|];split;[right;lia|];split;[discriminate|exact A7])) as E7.
 rewrite Q7 in E7.
 intros [P8 Q8]. pose proof (U (ExAluIssue.pcsel e) 107 1 ltac:(split;[exact P8|];split;[right;lia|];split;[discriminate|exact A8])) as E8.
 rewrite Q8 in E8.
 intros [P9 Q9]. pose proof (U (ExAluIssue.enable e) 109 1 ltac:(split;[exact P9|];split;[right;lia|];split;[discriminate|exact A9])) as E9.
 rewrite Q9 in E9.
 rewrite Z.add_0_r in E9. unfold registered. repeat split;assumption.
Qed.
Section Lane0.
Import ExAluDispatch0.
Lemma retain0 st after :
 PrfEdge.timing st after -> flag st 52756=false ->
 registered st after 236560.
Proof.
 intros T N. refine (register st after path old fresh (ExAluEnable.fire port) more 236560
 T captured chosen extra_fields N _ _ _ _ _ _ _ _ _ _);vm_compute;repeat constructor.
Qed.
End Lane0.
Section Lane1.
Import ExAluDispatch1.
Lemma retain1 st after :
 PrfEdge.timing st after -> flag st 52813=false ->
 registered st after 236734.
Proof.
 intros T N. refine (register st after path old fresh (ExAluEnable.fire port) more 236734
 T captured chosen extra_fields N _ _ _ _ _ _ _ _ _ _);vm_compute;repeat constructor.
Qed.
End Lane1.
Section Lane2.
Import ExAluDispatch2.
Lemma retain2 st after :
 PrfEdge.timing st after -> flag st 52849=false ->
 registered st after 236792.
Proof.
 intros T N. refine (register st after path old fresh (ExAluEnable.fire port) more 236792
 T captured chosen extra_fields N _ _ _ _ _ _ _ _ _ _);vm_compute;repeat constructor.
Qed.
End Lane2.
Section Lane3.
Import ExAluDispatch3.
Lemma retain3 st after :
 PrfEdge.timing st after -> flag st 52886=false ->
 registered st after 236850.
Proof.
 intros T N. refine (register st after path old fresh (ExAluEnable.fire port) more 236850
 T captured chosen extra_fields N _ _ _ _ _ _ _ _ _ _);vm_compute;repeat constructor.
Qed.
End Lane3.
End StqFastTypeQBHeldPins.
