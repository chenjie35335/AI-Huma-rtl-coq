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
From Huma Require Import HumaDutWbRobMask HumaDutWbRobRest HumaDutWbRobEdge HumaDutWbRobRetained
 HumaDutSqNextEntries HumaDutCapture
 HumaDutWbRobTail0 HumaDutWbRobTail1 HumaDutWbRobTail2 HumaDutWbRobTail3 HumaDutWbRobTail4 HumaDutWbRobTail5 HumaDutWbRobTail6 HumaDutWbRobTail7.
From Huma Require Import HumaDutGprOriginCert HumaDutStqWrite.
From Huma Require Import HumaDutGprPermitPins HumaDutWbRobPending HumaDutWbRob HumaDutWbRobCapture HumaDutMatchExtract.
Import WbRobMask WbRobRest.

From Huma Require Import HumaDutResultCheck HumaDutPtwNextDrobCheck HumaDutNpcDeepLdEval HumaDutWbRobLanes.
From Huma Require Import HumaDutPipelineLoadPfCheck HumaDutPipelineLoadPfBank0 HumaDutPipelineLoadPfBank1 HumaDutPipelineLoadPfBank2 HumaDutPipelineLoadPfBank3.
Module PipelineLoadPfRows.
Import PipelineLoadPfCheck.
Definition checked n:=exists xs,test (row_at cells) (row_at inputs) n xs=true.
Lemma combined (ns:list nat) (xs:list (list rec)) :List.length ns=List.length xs -> map fst (List.combine ns xs)=ns.
Proof. revert xs. induction ns as [|n ns IH];intros [|a xs] H;try discriminate;[reflexivity|]. cbn;f_equal;apply IH;now injection H. Qed.
Lemma localize ps ins b probes:
 List.length probes=32%nat ->
 forallb (fun z=>test (PtwDrobCheck.cache cells ps) (PtwDrobCheck.cache inputs ins) (fst z) (snd z))
    (List.combine (seq b 32) probes)=true ->
 forall n,(b<=n<b+32)%nat -> checked n.
Proof.
 intros Len C n N.
 assert (X:In n (map fst (List.combine (seq b 32) probes))).
 { rewrite combined;[apply in_seq;lia|rewrite length_seq;lia]. }
 apply in_map_iff in X as [[a xs] [E I]]. cbn in E. subst a. exists xs.
 rewrite <-(restored ps ins). exact (proj1 (forallb_forall _ _) C _ I).
Qed.
Lemma physical n:(n<128)%nat -> checked n.
Proof.
 intro N.
 destruct (lt_dec n 32);[apply (localize _ _ _ PipelineLoadPfBank0.probes eq_refl PipelineLoadPfBank0.scanned n);lia|].
 destruct (lt_dec n 64);[apply (localize _ _ _ PipelineLoadPfBank1.probes eq_refl PipelineLoadPfBank1.scanned n);lia|].
 destruct (lt_dec n 96);[apply (localize _ _ _ PipelineLoadPfBank2.probes eq_refl PipelineLoadPfBank2.scanned n);lia|].
 destruct (lt_dec n 128);[apply (localize _ _ _ PipelineLoadPfBank3.probes eq_refl PipelineLoadPfBank3.scanned n);lia|]. lia.
Qed.
End PipelineLoadPfRows.
