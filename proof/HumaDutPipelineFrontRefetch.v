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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutPc HumaDutLdEnable HumaDutLdTrace
  HumaDutSlotsBank2 HumaDutCapture2 HumaDutStqTrace HumaDutStqProtocol
  HumaDutStqCommit HumaStore HumaDutReadRoute.
Import LoadLogic.
From Huma Require Import HumaDutWalkPorts HumaDutNpcRob.
From Huma Require Import HumaDutNpc HumaDutNpcCert HumaDutNpcTrace
 HumaDutMemoryValid HumaDutReclaim HumaDutSlotsBank0 HumaDutCapture0 HumaDutContNextPrefix.
Import MemoryValid.
From Huma Require Import HumaDutContNextGate.
Import ContGate.
From Huma Require Import HumaDutContNextSame HumaDutMatchSource HumaDutMatchFront
 HumaDutMatchFtqRead HumaDutPclenShared HumaDutMatchDiagJoint HumaDutMatchDiagVa
 HumaDutMatchDiagField HumaDutMatchDiagTrace HumaDutMatchDiagAll HumaDutStq HumaDutEnvironment.
From Huma Require Import HumaDutPipelineExtend HumaDutPipelineLanes
 HumaDutStqFastTypeQNoA HumaDutContAdjacent HumaDutFrontRetired HumaDutFrontPacket
 HumaDutFrontOrigin HumaDutFrontSweep HumaDutMatchFtqEdge HumaDutMatchDiag.
From Huma Require Import HumaDutPipelineAdjacent HumaDutPipelineAdjacentControl
 HumaDutPipelineAdjacentPredict HumaDutNpcDeepRecord HumaDutNpcNextOrigin HumaDutNpcNextBru
 HumaDutRobDoneGrant HumaDutWbRobRetained.
From Huma Require Import HumaDutPipelineAdjacentResolution HumaDutPipelineAdjacentSpan
 HumaDutPipelineAdjacentCursor.
From Huma Require Import HumaDutPipelineAdjacentPacket HumaDutPipelineAdjacentDirection
 HumaDutPipelineFrontDirection HumaDutPipelineAdjacentRank HumaDutNpcDeepJalWriteHistory
 HumaDutNpcDeepJalRead HumaDutMatchFtqOrigin.
From Huma Require Import HumaDutPipelineAdjacentBlock HumaDutPipelineAdjacentSeam HumaDutNpcDeepPorts.
From Huma Require Import HumaDutPipelineAdjacentBase HumaDutPipelineAdjacentHit.
From Huma Require Import HumaDutPipelineAdjacentAcross HumaDutPipelineAdjacentOrigin
 HumaDutNpcDeepJalFifoTrace HumaDutNpcDeepJalIbRank HumaDutNpcDeepJalIbOrigin.
From Huma Require Import HumaDutPipelineAdjacentForecast HumaDutPipelineAdjacentEnd
 HumaDutPipelineAdjacentPlain HumaDutPipelineAdjacentCorrection HumaDutRobDonePhysical.
From Huma Require Import HumaDutPipelineAdjacentFlow HumaDutPipelineFrontSeq.
From Huma Require Import HumaDutFrontCount HumaDutPtabCount HumaDutMatchDecodeBus HumaDutCacheFlush.
From Huma Require Import HumaDutMatchFtqLogic HumaDutFaFlow HumaDutFaCount.
Module PipelineFrontRefetch.
Import MatchFront MatchDecodeBus.
Lemma save init env s j k p n a q m z u v :
 DutTrace.legal init env s (S j) -> powered (env j)=true ->
 row_at cells p n=Some (EdgeRetire.register k 32 a) ->
 row_at cells q m=Some (assignment a 32 (VExprCond (node 2) (node z) (RV.lit 32 0))) ->
 located u v z 32 -> word (cycle s (S j)) k=word (cycle s j) z.
Proof.
 intros L P C A W.
 destruct (reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as (d&H&B).
 destruct (DutEdge.at_edge _ _ _ _ L) as (e&G&U).
 rewrite P in B.
 pose proof (EdgeRetire.capture _ _ _ _ _ _ _ _ q m G U C ltac:(unfold located;rewrite A;split;reflexivity) ltac:(lia)) as X.
 replace (word (cycle s (S j)) k) with (word (cycle s j) a) by (unfold word,cycle;now rewrite X).
 exact (MatchFtqBus.same d (cycle s j) _ _ _ (LoadLogic.mux d (cycle s j) H a q m 32 2 (node z) (RV.lit 32 0)
   true (word (cycle s j) z) 0 A ltac:(lia) B (PhysicalPc.get _ _ H _ _ _ _ W)
   ltac:(split;[lia|reflexivity]))).
Qed.
Lemma select_pc d st:observed d st ->
 word st 168277=(if PtabCount.clear st then
   if FrontCount.clear st then word st 260322 else word st 260570
  else word st 262134).
Proof.
 intro H.
 pose proof (LoadLogic.mux d st H 158744 14 109 32 260323 (node 260322) (node 260570)
  _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) (FrontCount.clearing _ _ H)
  (PhysicalPc.get _ _ H 260322 32 865 1263 ltac:(vm_compute;auto))
  (PhysicalPc.get _ _ H 260570 32 866 7 ltac:(vm_compute;auto))) as B.
 exact (MatchFtqBus.same d st _ _ _ (LoadLogic.mux d st H 168277 57 328 32 158743 (node 158744) (node 262134)
  _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) (PtabCount.clearing _ _ H) B
  (PhysicalPc.get _ _ H 262134 32 867 324 ltac:(vm_compute;auto)))).
Qed.
Theorem next init env s j :
 DutTrace.legal init env s (S j) -> powered (env j)=true ->
 let st:=cycle s (S j) in PtabCount.clear st=true ->
 word st 168277=(if FrontCount.clear st then word (cycle s j) 158389 else word (cycle s j) 277363).
Proof.
 intros L P st C. destruct (Frame.at_edge _ _ _ _ L) as (d&H).
 rewrite (select_pc d st H),C. destruct (FrontCount.clear st).
 - exact (save _ _ _ _ 260322 865 1263 331212 381 593 158389 380 153 L P
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)).
 - exact (save _ _ _ _ 260570 866 7 331043 360 180 277363 359 174 L P
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)).
Qed.
(* When the fetch-address FIFO was full, the BPU saves the refetch PC
   instead of issuing it. The first request uses it on the next beat. *)
Lemma held init env s x :
 DutTrace.legal init env s (S x) -> powered (env x)=true ->
 PtabCount.clear (cycle s x)=true -> FaCount.push (cycle s x)=false ->
 PtabCount.clear (cycle s (S x))=false ->
 word (cycle s (S x)) 168277=word (cycle s x) 168277.
Proof.
 intros L P C F D.
 destruct (Frame.at_edge _ _ _ _ L) as [e E].
 rewrite (select_pc e (cycle s (S x)) E),D.
 rewrite (save _ _ _ _ 262134 867 324 277634 509 60 279179 507 68 L P
  ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)).
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 set (st:=cycle s x) in *.
 rewrite (FaFlow.issue d st H) in F.
 pose proof (PtabCount.clearing d st H) as K. rewrite C in K.
 pose proof (tap_bit d st H 168251 359 167 ltac:(vm_compute;auto)) as G. rewrite F in G.
 pose proof (LoadLogic.mux d st H 168276 504 397 32 168251 (node 328722) (node 158744)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) G
    (PhysicalPc.get _ _ H 328722 32 503 650 ltac:(vm_compute;auto))
    (PhysicalPc.get _ _ H 158744 32 14 109 ltac:(vm_compute;auto))) as A.
 pose proof (LoadLogic.mux d st H 279179 507 68 32 158743 (node 168276) (node 279173)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) K A
    (PhysicalPc.get _ _ H 279173 32 504 795 ltac:(vm_compute;auto))) as B.
 pose proof (LoadLogic.mux d st H 168277 57 328 32 158743 (node 158744) (node 262134)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) K
    (PhysicalPc.get _ _ H 158744 32 14 109 ltac:(vm_compute;auto))
    (PhysicalPc.get _ _ H 262134 32 867 324 ltac:(vm_compute;auto))) as Z.
 exact (eq_trans (MatchFtqBus.same d st _ _ _ B) (eq_sym (MatchFtqBus.same d st _ _ _ Z))).
Qed.
End PipelineFrontRefetch.
