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
From Huma Require Import HumaDutExMulPermit HumaDutExMulDest HumaDutExMulEnable HumaDutExMulIdle
 HumaDutExMulAccept HumaDutExMulReady HumaDutExMulComplete HumaDutExMulInsert HumaDutExMul
 HumaDutExMulProducer HumaDutExMulResult HumaDutStatusBits.
From Huma Require HumaMul.
Module ExMulWrite.
Import StatusBits.
Theorem trace0 start env snapshots j c :
  DutTrace.legal start env snapshots (S (S (S j))) ->
  DutTrace.signal (env j) reset_n_id 1 1 -> DutTrace.signal (env (S j)) reset_n_id 1 1 ->
  let st := fst (snapshots j) in let mid := fst (snapshots (S j)) in let after := fst (snapshots (S (S j))) in
  let wb := fst (snapshots (S (S (S j)))) in let tag := field (word st 16304) 158 7 in
  flag st 52775 = true -> field (word st 16304) 0 5 = 14 ->
  field (word st 16304) 114 3 = HumaMul.code c -> field (word st 16304) 117 1 = 0 ->
  field (word st 16304) 126 1 = 1 -> tag<>0 ->
  word mid 236944 = 0 -> flag mid 53563 = false -> flag after 53563 = false ->
  flag after PhysicalGuard.running = true -> flag wb PhysicalGuard.running = true ->
  ExMulProducer.unique after tag ExMulResult.lane0 ->
  Arb.write wb tag = Some (HumaMul.expected c (word st 333944) (word st 332044)).
Proof.
  intros L R R1 st mid after wb tag I U F W Den NZ V M N A Y Z.
  pose proof (DutEdge.previous _ _ _ _ L) as L2.
  pose proof (DutEdge.previous _ _ _ _ L2) as L1.
  pose proof (PrfEdge.running _ _ _ _ L1 R) as T.
  pose proof (PrfEdge.running _ _ _ _ L2 R1) as T1.
  destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L1)) as [d H].
  destruct (Frame.at_edge _ _ _ _ L1) as [a J].
  destruct (Frame.at_edge _ _ _ _ L2) as [b K].
  destruct (ExMulPermit.no_flush _ _ J M) as [M0 M1].
  destruct (ExMulEnable.pushed _ _ _ T ExMulEnable.wired0 (conj I U)) as [Fire Valid].
  pose proof (ExMulEnable.enabled _ _ _ J ExMulEnable.wired0 Valid M0 M1) as En.
  destruct (ExMulIdle.accepted _ _ J _ ExMulIdle.valid0 V En) as [Acc Empty].
  pose proof (ExMulAccept.push0 _ _ J ExMulAccept.p0 (or_introl eq_refl)
      ExMulAccept.valid0 Acc Empty) as Ins.
  pose proof (ExMulReady.started _ _ ExMulReady.p0 T1 ExMulReady.table0 ExMulInsert.valid00
      (ExMulReady.fresh_bit (word mid 324545) (word mid 236242) (word mid 236259)
        (word mid 236241) (word mid 52739)) Ins) as Q.
  destruct (ExMulComplete.done _ _ K ExMulComplete.p0 ExMulComplete.checked0
    (ExMul.pipe0 _ _ K) N Q) as [S C].
  pose proof (ExMulDest.dest0 _ _ _ _ _ _ T T1 H J K Fire Den Ins S C) as D.
  pose proof (ExMulPermit.permit0 _ _ K A N C D) as P.
  pose proof (ExMulProducer.trace0 _ _ _ _ c L2 R R1 I U F W V M0 M1 N P Z) as G.
  pose proof (ArbIssue.on_trace _ _ _ _ tag L NZ) as B. fold wb after in B.
  rewrite B,Y. exact G.
Qed.
Theorem trace2 start env snapshots j c :
  DutTrace.legal start env snapshots (S (S (S j))) ->
  DutTrace.signal (env j) reset_n_id 1 1 -> DutTrace.signal (env (S j)) reset_n_id 1 1 ->
  let st := fst (snapshots j) in let mid := fst (snapshots (S j)) in let after := fst (snapshots (S (S j))) in
  let wb := fst (snapshots (S (S (S j)))) in let tag := field (word st 16623) 158 7 in
  flag st 52847 = true -> field (word st 16623) 0 5 = 14 ->
  field (word st 16623) 114 3 = HumaMul.code c -> field (word st 16623) 117 1 = 0 ->
  field (word st 16623) 126 1 = 1 -> tag<>0 ->
  word mid 236957 = 0 -> flag mid 53563 = false -> flag after 53563 = false ->
  flag after PhysicalGuard.running = true -> flag wb PhysicalGuard.running = true ->
  ExMulProducer.unique after tag ExMulResult.lane2 ->
  Arb.write wb tag = Some (HumaMul.expected c (word st 333694) (word st 331898)).
Proof.
  intros L R R1 st mid after wb tag I U F W Den NZ V M N A Y Z.
  pose proof (DutEdge.previous _ _ _ _ L) as L2.
  pose proof (DutEdge.previous _ _ _ _ L2) as L1.
  pose proof (PrfEdge.running _ _ _ _ L1 R) as T.
  pose proof (PrfEdge.running _ _ _ _ L2 R1) as T1.
  destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L1)) as [d H].
  destruct (Frame.at_edge _ _ _ _ L1) as [a J].
  destruct (Frame.at_edge _ _ _ _ L2) as [b K].
  destruct (ExMulPermit.no_flush _ _ J M) as [M0 M1].
  destruct (ExMulEnable.pushed _ _ _ T ExMulEnable.wired2 (conj I U)) as [Fire Valid].
  pose proof (ExMulEnable.enabled _ _ _ J ExMulEnable.wired2 Valid M0 M1) as En.
  destruct (ExMulIdle.accepted _ _ J _ ExMulIdle.valid2 V En) as [Acc Empty].
  pose proof (ExMulAccept.push0 _ _ J ExMulAccept.p2 (or_intror eq_refl)
      ExMulAccept.valid2 Acc Empty) as Ins.
  pose proof (ExMulReady.started _ _ ExMulReady.p2 T1 ExMulReady.table2 ExMulInsert.valid20
      (ExMulReady.fresh_bit (word mid 324233) (word mid 236764) (word mid 236781)
        (word mid 236763) (word mid 52826)) Ins) as Q.
  destruct (ExMulComplete.done _ _ K ExMulComplete.p2 ExMulComplete.checked2
    (ExMul.pipe2 _ _ K) N Q) as [S C].
  pose proof (ExMulDest.dest2 _ _ _ _ _ _ T T1 H J K Fire Den Ins S C) as D.
  pose proof (ExMulPermit.permit2 _ _ K A N C D) as P.
  pose proof (ExMulProducer.trace2 _ _ _ _ c L2 R R1 I U F W V M0 M1 N P Z) as G.
  pose proof (ArbIssue.on_trace _ _ _ _ tag L NZ) as B. fold wb after in B.
  rewrite B,Y. exact G.
Qed.
End ExMulWrite.
