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
From Huma Require Import HumaDutExLoadMux.
Import ExLoadMux.
From Huma Require Import HumaDutExLoadPort HumaStore.
From Huma Require Import HumaDutPipelineLoadExtract HumaDutPtwNextQuery HumaDutExLoadResponse HumaDutRobFlags.
From Huma Require Import HumaDutPipelineLoadExtend HumaDutPipelineWriteParkPins HumaDutNpcBankCheck HumaDutLoadHistory.
From Huma Require Import HumaDutPipelineLoadShifted.
From Huma Require Import HumaDutPipelineLoadExpandPins.
From Huma Require Import HumaDutPipelineLoadExpand HumaDutExLoadArray HumaDutExLoadMeta
 HumaDutPipelineWriteIndex HumaDutPipelineLoadRawPins HumaDutStqPack.
From Huma Require Import HumaDutPipelineLoadCachePins HumaDutLdOwnerRead HumaDutExLoadAgUpdate.
From Huma Require Import HumaDutCapture HumaDutExMulCapture HumaDutPipelineLoadCache
 HumaDutNpcDeepLdIqLsuStage HumaDutNpcDeepLdIqLsuHasData HumaDutNpcDeepLdIqLsuPort HumaDutExLoadQueue
 HumaDutPipelineLoadEqual.
Module PipelineLoadDirect.
Import PipelineLoadShifted PipelineLoadExpandPins NpcDeepLdIqLsuStage ExMulCapture.
Definition src_lane i:= t (src (line1 i)) 86 42.
Definition ctl i:=fst (fst (fst (NpcDeepLdIqLsuHasData.path i))).
Definition intermediate i:=nth (i-14) [L 94283 526 798;L 94309 526 932;L 94334 526 938;L 94360 526 944] (L 0 0 0).
Definition lane i:=nth (17-i) ExLoadQueue.lanes (List.hd (ExLoadQueue.Queue
  (PipelineLoadCachePins.bank i) (ctl i) (ctl i) (ctl i) (ctl i) (ctl i) (src_lane i)) ExLoadQueue.lanes).
Definition layout i:=
 let f:=forward i in let c:=cache i in
 id (ExLoadQueue.first (lane i))=NpcDeepLdIqLsuPort.bank_id i /\
 width f=3 /\ off f=0 /\ atwidth (ctl i) 1 /\
 Capture.ff 3 (direct (meta f) 3) (src_lane i) /\
 drives (intermediate i) 32 (VExprCond (op (ctl i)) (op (result f)) (op (result c))) /\
 Capture.ff 32 (direct (ExLoadQueue.immediate (lane i)) 32) (direct (intermediate i) 32).
Lemma cert i:(14<=i<18)%nat -> layout i.
Proof.
 intro I. assert (A:i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) by lia.
 destruct A as [->|[->|[->| ->]]];vm_compute;repeat constructor;discriminate.
Qed.
Definition chosen st i:=flag st (id (ctl i)).
Definition fn st i:=word st (id (meta (forward i))).
Definition address st i:=if chosen st i then word st (PipelineWriteIndex.index i) else PipelineWriteIndex.response st i.
Definition field st i:=if chosen st i then fn st i else ExLoadAgUpdate.stored st (address st i).
Definition shifted st i:=if chosen st i then word st (id (arg (forward i))) else
 PipelineLoadExtract.lane (word st (id(PipelineLoadRawPins.port i))) (word st (LdOwnerRead.ff (address st i) 9)).
Theorem value init env s p i op:
 DutTrace.legal init env s (S p) -> (14<=i<18)%nat ->
 LoadHistory.loads op=true ->
 let st:=fst(s p) in
 field st i=LoadHistory.funct3 op ->
 PipelineLoadEqual.payload (fst(s(S p))) (lane i)=PipelineLoadExtract.extract op (shifted st i).
Proof.
 intros L I K st F.
 destruct (cert _ I) as (_&W&O&C&Cap&D&Latch).
 destruct (PipelineLoadExpand.ports i I) as [A B].
 pose proof A as (_&_&_&_&_&_&_&_&Z1). pose proof B as (_&_&_&_&_&_&_&_&Z2).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (DutEdge.at_edge _ _ _ _ L) as [g [G U]].
 pose proof (Capture.capture _ _ _ G U _ _ _ Latch) as Q.
 change (PipelineLoadEqual.payload (fst(s(S p))) (lane i)=word st (id (intermediate i))) in Q.
 rewrite Q. unfold st. rewrite (ExLoadResponse.conditional _ _ G _ 32 _ _ _ _ _ _ ltac:(lia) D (tap_bit _ _ G _ _ _ C)
   (PhysicalPc.get _ _ G _ _ _ _ (width_of _ _ _ Z1)) (PhysicalPc.get _ _ G _ _ _ _ (width_of _ _ _ Z2))).
 destruct (ExLoadMux.frame _ _ _ _ P) as [d [H R]].
 unfold shifted,field,address in *. fold st. fold (chosen st i).
 destruct (chosen st i) eqn:Ch.
 - apply (PipelineLoadExpand.operation _ _ _ _ H R A ltac:(lia) K).
   unfold PipelineLoadExpand.f3. fold st. rewrite O.
   change (bitSlice (fn st i) 0 3=LoadHistory.funct3 op).
   rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.div_1_r.
   pose proof (proj1 (proj1 A)) as I0. unfold PipelineLoadShifted.low in I0. rewrite W in I0.
   rewrite Z.mod_small by exact (proj1 (PhysicalPc.get _ _ H _ _ _ _ I0)).
   exact F.
 - exact (PipelineLoadCache.decoded _ _ H R i I _ K F).
Qed.
End PipelineLoadDirect.
