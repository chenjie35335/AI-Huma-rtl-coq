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
From Huma Require Import HumaDutExMulIdle HumaDutExMulEnable HumaDutExMulIssue HumaDutExMulDispatch
  HumaDutStatusBits.
From Huma Require HumaMul.
Module ExMulExecute.
Import StatusBits.
(* From the issue packet and the two register operands through the
   dispatch register, multiplier, slot insertion and winner mux. *)
Theorem trace0 start env snapshots j c :
  DutTrace.legal start env snapshots (S (S j)) ->
  DutTrace.signal (env j) reset_n_id 1 1 -> DutTrace.signal (env (S j)) reset_n_id 1 1 ->
  let st := fst (snapshots j) in let mid := fst (snapshots (S j)) in let after := fst (snapshots (S (S j))) in
  flag st 52775 = true -> field (word st 16304) 0 5 = 14 ->
  field (word st 16304) 114 3 = HumaMul.code c -> field (word st 16304) 117 1 = 0 ->
  word mid 236944 = 0 -> flag mid 89879 = false -> flag mid 236994 = false ->
  flag after 53563 = false ->
  flag after 56672 = true /\
  word after 53437 = HumaMul.expected c (word st 333944) (word st 332044) /\
  bitSlice (word after 53201) 146 153 = field (word st 16304) 158 7.
Proof.
  intros L R R1 st mid after I U F W V M N A.
  pose proof (DutEdge.previous _ _ _ _ L) as L1.
  pose proof (PrfEdge.running _ _ _ _ L1 R) as T.
  destruct (Frame.at_edge _ _ _ _ L1) as [a J].
  destruct (ExMulEnable.pushed _ _ _ T ExMulEnable.wired0 (conj I U)) as [Fire Valid].
  pose proof (ExMulEnable.enabled _ _ _ J ExMulEnable.wired0 Valid M N) as En.
  pose proof T as D. destruct D as (d & b & H & _).
  pose proof (ExMulIssue.issue0 d st H Fire) as Q.
  destruct (ExMulDispatch.dispatch _ _ _ _ _ _ T ExMulDispatch.checked0 Q) as (Tag & X & Y & C & Z).
  cbn [ExMulDispatch.p0 ExMulDispatch.dest ExMulDispatch.src1 ExMulDispatch.src2
       ExMulDispatch.func ExMulDispatch.isword id] in Tag,X,Y,C,Z.
  fold st mid in Tag,X,Y,C,Z. rewrite F in C. rewrite W in Z.
  pose proof (ExMulIdle.trace0 _ _ _ _ c L R1 C ltac:(unfold flag;fold mid;rewrite Z;reflexivity) V En A) as G.
  fold mid after in G. rewrite X,Y,Tag in G. exact G.
Qed.
Theorem trace2 start env snapshots j c :
  DutTrace.legal start env snapshots (S (S j)) ->
  DutTrace.signal (env j) reset_n_id 1 1 -> DutTrace.signal (env (S j)) reset_n_id 1 1 ->
  let st := fst (snapshots j) in let mid := fst (snapshots (S j)) in let after := fst (snapshots (S (S j))) in
  flag st 52847 = true -> field (word st 16623) 0 5 = 14 ->
  field (word st 16623) 114 3 = HumaMul.code c -> field (word st 16623) 117 1 = 0 ->
  word mid 236957 = 0 -> flag mid 89879 = false -> flag mid 236994 = false ->
  flag after 53563 = false ->
  flag after 56756 = true /\
  word after 53444 = HumaMul.expected c (word st 333694) (word st 331898) /\
  bitSlice (word after 53218) 146 153 = field (word st 16623) 158 7.
Proof.
  intros L R R1 st mid after I U F W V M N A.
  pose proof (DutEdge.previous _ _ _ _ L) as L1.
  pose proof (PrfEdge.running _ _ _ _ L1 R) as T.
  destruct (Frame.at_edge _ _ _ _ L1) as [a J].
  destruct (ExMulEnable.pushed _ _ _ T ExMulEnable.wired2 (conj I U)) as [Fire Valid].
  pose proof (ExMulEnable.enabled _ _ _ J ExMulEnable.wired2 Valid M N) as En.
  pose proof T as D. destruct D as (d & b & H & _).
  pose proof (ExMulIssue.issue2 d st H Fire) as Q.
  destruct (ExMulDispatch.dispatch _ _ _ _ _ _ T ExMulDispatch.checked2 Q) as (Tag & X & Y & C & Z).
  cbn [ExMulDispatch.p2 ExMulDispatch.dest ExMulDispatch.src1 ExMulDispatch.src2
       ExMulDispatch.func ExMulDispatch.isword id] in Tag,X,Y,C,Z.
  fold st mid in Tag,X,Y,C,Z. rewrite F in C. rewrite W in Z.
  pose proof (ExMulIdle.trace2 _ _ _ _ c L R1 C ltac:(unfold flag;fold mid;rewrite Z;reflexivity) V En A) as G.
  fold mid after in G. rewrite X,Y,Tag in G. exact G.
Qed.
End ExMulExecute.
