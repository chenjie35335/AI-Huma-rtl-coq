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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWalkNextIqArray.
Import MatchFtqBus WalkIq.
From Huma Require Import HumaDutWalkNextIqMask HumaDutStqPack.
From Huma Require Import HumaDutWalkNextIqRead HumaDutArbBus HumaDutLoadCore HumaDutStqWrite HumaDutWalkNextIqFlat.
Import ArbBus LoadLogic.
From Huma Require Import HumaDutWbRobMask HumaDutPclenFifoData HumaDutPtabCount HumaDutPtabFlow HumaDutMatchFront HumaDutStq.
From Huma Require Import HumaDutPtabPipeline HumaDutPtabIssue HumaDutPtabCredit HumaDutMatchPipeEdge
 HumaDutMatchTree HumaDutMatchExtract HumaDutMatchDecodeBus HumaDutReadRoute HumaDutCsrIrq HumaDutWbRobRetained.
Import MatchFront.
From Huma Require Import HumaDutNpcDeepJalFaPipe HumaDutNpcDeepJalPtabOrigin HumaDutNpcDeepJalFifoBase.
Module NpcDeepJalFaLaunch.
Lemma fired d st: observed d st -> flag st 168251=true -> flag st 158764=true.
Proof.
 intros H F.
 pose proof (tap_bit d st H 158761 96 153 ltac:(vm_compute;auto)) as K.
 pose proof (CsrIrq.land d st H 158763 105 647 158762 158761 _ _ ltac:(vm_compute;reflexivity)
  (tap_bit d st H 158762 58 3 ltac:(vm_compute;auto)) K) as A.
 pose proof (CsrIrq.land d st H 168247 357 419 168246 158763 _ _ ltac:(vm_compute;reflexivity)
  (tap_bit d st H 168246 356 420 ltac:(vm_compute;auto)) A) as B.
 pose proof (CsrIrq.land d st H 168249 358 406 168247 168248 _ _ ltac:(vm_compute;reflexivity) B
  (tap_bit d st H 168248 115 246 ltac:(vm_compute;auto))) as C.
 pose proof (CsrIrq.land d st H 168250 110 152 158763 158743 _ _ ltac:(vm_compute;reflexivity) A
   (PtabCount.clearing _ _ H)) as D.
 pose proof (CsrIrq.lor d st H 168251 359 167 168249 168250 _ _ ltac:(vm_compute;reflexivity) C D) as E.
 rewrite (ReadRoute.bit_value _ _ _ _ E) in F.
 rewrite (ReadRoute.bit_value _ _ _ _ (CsrIrq.land d st H 158764 360 170 168251 158761 _ _
    ltac:(vm_compute;reflexivity) E K)),F. cbn.
 destruct (flag st 158761);[reflexivity|]. rewrite !andb_false_r in F. discriminate.
Qed.
Theorem sent init env s p: DutTrace.legal init env s p -> (0<p)%nat -> PtabCount.push (cycle s p)=true ->
 exists t,p=S(S t) /\ flag (cycle s t) 158764=true /\ word (cycle s p) 262235=word (cycle s t) 168277.
Proof.
 intros L B T. destruct p as [|p];[lia|].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 rewrite (proj1 (PtabIssue.pins d (cycle s (S p)) H)),andb_true_iff in T.
 destruct T as [R _]. unfold cycle in R. rewrite (proj2 (PtabPipeline.capture _ _ _ _ L)),andb_true_iff in R.
 destruct R as [E C]. destruct p as [|p].
 - rewrite (MatchPipeEdge.begin_reset _ _ _ _ L) in E. discriminate.
 - pose proof (DutEdge.previous _ _ _ _ L) as P.
   destruct (Frame.at_edge _ _ _ _ P) as [a A].
   rewrite (proj2 (PtabIssue.pins a _ A)),!andb_true_iff in C.
   destruct C as [[V _] _]. rewrite (proj1 (PtabPipeline.capture _ _ _ _ P)),andb_true_iff in V.
   destruct V as [X Y]. exists p. split;[reflexivity|]. split.
   + destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ P)) as [b U]. exact (fired _ _ U Y).
   + exact (eq_trans (proj2 (NpcDeepJalFaPipe.capture _ _ _ _ L E)) (proj1 (NpcDeepJalFaPipe.capture _ _ _ _ P X))).
Qed.
Lemma stored s j q p:PtabFlow.stored s j q=Some p -> (p<j)%nat /\ PtabCount.push (cycle s p)=true.
Proof.
 induction j as [|j IH];[discriminate|]. cbn [PtabFlow.stored].
 destruct (PtabCount.push (cycle s j) && _) eqn:E.
 - intro G. injection G as <-. apply andb_true_iff in E. split;[lia|exact (proj1 E)].
 - intro G. destruct (IH G). split;[lia|assumption].
Qed.
Lemma pushed s k p:PtabFlow.source s k=Some p -> (p<=k)%nat /\ PtabCount.push (cycle s p)=true.
Proof.
 unfold PtabFlow.source. cbv zeta. destruct (PtabCount.size _=?0).
 - destruct (PtabCount.push _) eqn:F;[intro E;injection E as <-;auto|discriminate].
 - intro G. destruct (stored _ _ _ _ G). split;[lia|assumption].
Qed.
Theorem pc init env s k p: DutTrace.legal init env s k -> (0<p)%nat -> PtabFlow.source s k=Some p ->
 exists t,p=S(S t) /\ flag (cycle s t) 158764=true /\
 NpcDeepJalFifoBase.fetch (cycle s k)=word (cycle s t) 168277.
Proof.
 intros L P O. destruct (pushed _ _ _ O) as [K W].
 destruct (sent _ _ _ _ (WbRobRetained.prefix _ _ _ _ p L K) P W) as (t&T&F&A).
 exists t. exact (conj T (conj F (eq_trans (NpcDeepJalPtabOrigin.pc _ _ _ _ _ L O) A))).
Qed.
End NpcDeepJalFaLaunch.
