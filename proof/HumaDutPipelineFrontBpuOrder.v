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
From Huma Require Import HumaDutStqWrite HumaDutPtabCredit.
From Huma Require Import HumaDutPipelineFrontBpuPc HumaDutPipelineFrontRefetch.
From Huma Require Import HumaDutPipelineFrontBpuControl HumaDutPipelineAdjacentBpu
 HumaDutPipelineFrontPrediction HumaDutPtabPipeline HumaDutPtabIssue HumaDutMatchPipeEdge
 HumaDutNpcDeepJalFaPipe.
Module PipelineFrontBpuOrder.
Import PipelineFrontBpuPc PtabCredit MatchFront MatchDecodeBus.
Definition young st:=if r0 st then word st 262135 else word st 262134.
Definition oldest st:=if r1 st then word st 262235 else young st.
Section Order.
Variables (init:State) (env:nat->State) (s:nat->IFF).
Let atc:=cycle s.
Lemma edge j:DutTrace.legal init env s (S j) -> powered (env j)=true ->
 let st:=atc j in let u:=atc (S j) in
 r0 u=issue st /\ r1 u=(r0 st && negb (PtabCount.clear st) && negb (override st)) /\
 word u 262135=word st 168277 /\ word u 262235=word st 262135 /\
 word u 262134=pc_d st.
Proof.
 intros L P st u.
 destruct (PtabPipeline.capture _ _ _ _ L) as [X Y]. rewrite P in X,Y.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (NpcDeepJalFaPipe.capture _ _ _ _ L P) as [A B].
 exact (conj X (conj (eq_trans Y (proj2 (PtabIssue.pins _ _ H)))
    (conj A (conj B (PipelineFrontBpuControl.pc _ _ _ _ L P))))).
Qed.
Lemma latest j:DutTrace.legal init env s j -> (0<j)%nat ->
 r0 (atc j)=true -> word (atc j) 262134=word (atc j) 262155.
Proof.
 destruct j as [|j];[lia|]. intros L _ X.
 assert (P:powered (env j)=true).
 { exact (proj1 (andb_prop _ _ (eq_trans (eq_sym (proj1 (PtabPipeline.capture _ _ _ _ L))) X))). }
 destruct (edge _ L P) as (I&_&_&_&D).
 pose proof (proj1 (PipelineAdjacentBpu.capture _ _ _ _ L P)) as Z. fold atc in Z. rewrite D,Z.
 unfold pc_d. now rewrite <- I,X.
Qed.
Lemma chain j:DutTrace.legal init env s j -> (0<j)%nat ->
 r1 (atc j)=true -> young (atc j)=word (atc j) 262254.
Proof.
 destruct j as [|j];[lia|]. intros L _ X.
 assert (P:powered (env j)=true).
 { exact (proj1 (andb_prop _ _ (eq_trans (eq_sym (proj2 (PtabPipeline.capture _ _ _ _ L))) X))). }
 assert (J:(0<j)%nat) by (destruct j;[rewrite (MatchPipeEdge.begin_reset _ _ _ _ L) in P;discriminate|lia]).
 destruct (edge _ L P) as (I&Y&B&_&D).
 rewrite Y,!andb_true_iff,!negb_true_iff in X. destruct X as [[R C] O].
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 destruct (Frame.at_edge _ _ _ _ K) as [d H].
 pose proof (proj2 (proj2 (proj2 (PipelineFrontBpuControl.pins d (atc j) H)) C)) as G.
 unfold young. rewrite I,B,D. unfold pc_d.
 pose proof (proj2 (PipelineAdjacentBpu.capture _ _ _ _ L P)) as Z.
 change (word (atc (S j)) 262254=(if stage1 (atc j) then word (atc j) 328633 else word (atc j) 262155)) in Z.
 rewrite Z,(PipelineFrontRefetch.select_pc d (atc j) H),C,O,(latest _ K J R).
 destruct (issue (atc j)) eqn:E;[now rewrite (proj2 (G eq_refl))|reflexivity].
Qed.
Lemma step j:DutTrace.legal init env s (S j) -> powered (env j)=true ->
 PtabCount.clear (atc j)=false ->
 oldest (atc (S j))=(if PtabCount.push (atc j) then final_pc (atc j) else oldest (atc j)).
Proof.
 intros L P C. pose proof (DutEdge.previous _ _ _ _ L) as K.
 assert (J:(0<j)%nat) by (destruct j;[rewrite (MatchPipeEdge.begin_reset _ _ _ _ L) in P;discriminate|lia]).
 destruct (edge _ L P) as (I&Y&B&T&D).
 destruct (Frame.at_edge _ _ _ _ K) as [d H]. set (st:=atc j) in *.
 destruct (PipelineFrontBpuControl.pins d st H) as (O&V&G).
 pose proof (proj2 (G C)) as S0.
 pose proof (proj1 (PtabIssue.pins d st H)) as Push. rewrite C,andb_true_r in Push.
 unfold oldest. rewrite Y,C,andb_true_r,T,Push.
 destruct (override st) eqn:W.
 - rewrite (O eq_refl). cbn [negb]. rewrite andb_false_r.
   assert (M:issue st=false) by (destruct (issue st);[destruct (S0 eq_refl);discriminate|reflexivity]).
   unfold young. rewrite I,M,D. unfold pc_d. now rewrite M,C,W.
 - cbn [negb]. rewrite andb_true_r.
   assert (Q:(if r1 st then final_pc st else if r1 st then word st 262235 else young st)=young st).
   { destruct (r1 st) eqn:E;[|reflexivity].
     refine (eq_trans (PipelineFrontPrediction.unchanged d st H _ W) (eq_sym (chain j K J _))).
     - exact Push.
     - exact E. }
   rewrite Q. unfold young. rewrite I,B,D,(PipelineFrontRefetch.select_pc d st H),C.
   destruct (r0 st);[reflexivity|]. unfold pc_d. rewrite C,W.
   destruct (issue st);[reflexivity|]. destruct (stage1 st);[specialize (V eq_refl);discriminate|reflexivity].
Qed.
Theorem pair p q:DutTrace.legal init env s q -> (p<q)%nat ->
 PtabCount.push (atc p)=true -> PtabCount.push (atc q)=true ->
 (forall a,(p<a<q)%nat -> PtabCount.push (atc a)=false) ->
 (forall a,(p<=a<q)%nat -> powered (env a)=true) ->
 (forall a,(p<=a<=q)%nat -> PtabCount.clear (atc a)=false) ->
 word (atc q) 262235=final_pc (atc p).
Proof.
 intros L B U V G R C.
 assert (W:forall b,(p<b<=q)%nat -> oldest (atc b)=final_pc (atc p)).
 { induction b as [|b IH];intro Y;[lia|].
   rewrite (step _ (WbRobRetained.prefix _ _ _ _ (S b) L ltac:(lia)) (R b ltac:(lia)) (C b ltac:(lia))).
   destruct (Nat.eq_dec p b) as [->|Z].
   - now rewrite U.
   - rewrite (G b ltac:(lia)). apply IH. lia. }
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 rewrite (proj1 (PtabIssue.pins d (atc q) H)),andb_true_iff in V.
 specialize (W q ltac:(lia)). unfold oldest in W. now rewrite (proj1 V) in W.
Qed.
End Order.
End PipelineFrontBpuOrder.
