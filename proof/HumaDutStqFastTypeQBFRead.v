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
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutWbRob HumaDutWbRobSelect HumaDutWbRobLine HumaDutWbRobMask
  HumaDutLoadAddress.
From Huma Require Import HumaDutWbRobStep HumaDutWbRobPending HumaDutWbRobRest HumaDutWbRobCapture HumaDutWbRobEdge HumaDutReclaim HumaDutCapture HumaDutRobDoneIndex HumaDutMatchFtqLogic.
From Huma Require Import HumaDutStqFastTypeQBFBits HumaDutWbRobReflect HumaDutResultCheck HumaDutStqFastTypeQPulse HumaDutStq HumaDutStqUpdate.
From Huma Require Import HumaDutStqFastTypeQBFCert HumaDutStqFastTypeQPeek HumaDutStqFastTypeQValid HumaDutStqFastTypeQBPayloadFault HumaDutStqArray HumaDutMemReadyQueue HumaDutStqFastTypeQBPayloadValid.
Module StqFastTypeQBFRead.
Import WbRob WbRobMask WbRobStep Select.
Local Notation net := (row_at cells).

Import StqFastTypeQBFBits StqFastTypeQBFCert WbRobRest.
Module Pulse:=StqFastTypeQPulse.
Definition received st i:=StqFastTypeQBPayloadFault.fault st (StqFastTypeQValid.target st i).
Lemma fault start env s j i : DutTrace.legal start env s j -> (i<3)%nat ->
 let st:=fst(s j) in (pick st 1 (StqUpdate.read_field (Pulse.field i) 166 162)=?1)=received st i.
Proof.
 intros L I st. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
 destruct (StqFastTypeQPeek.read _ _ H i I U) as [Q V]. fold st in Q,V.
 pose proof (MemReadyQueue.fields _ Q) as K. unfold MemReadyQueue.layout in K. rewrite !andb_true_iff in K.
 unfold pick,StqUpdate.read_field. cbn [offset Bus.key]. rewrite V.
 unfold received,StqFastTypeQBPayloadFault.fault,StqFastTypeQBPayloadValid.available. f_equal.
 exact (StqArray.field_value st _ 162 13 1 1 Q (proj2 (proj1 (proj1 (proj1 (proj1 K))))) ltac:(lia) ltac:(lia)).
Qed.
End StqFastTypeQBFRead.
