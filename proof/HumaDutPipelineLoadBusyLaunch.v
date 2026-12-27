From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutIssueHistory HumaDutPipelineIssue.
From Huma Require Import HumaDutPipelineOccupancy HumaDutNpcDeepLdIqStage HumaDutNpcDeepLdIqReady
 HumaDutNpcDeepLdIqOcc.
From Huma Require Import HumaDutNpcDeepLdIqLayout HumaDutNpcDeepLdIqActive HumaDutNpcDeepLdIqWrite
 HumaDutNpcDeepLdIqRead HumaDutNpcDeepLdIqOneHot HumaDutNpcDeepLdIqStay HumaDutNpcDeepLdIqPop
 HumaDutNpcDeepLdIqOrder HumaDutNpcDeepLdIqAllocated HumaDutNpcDeepLdIqGrant
 HumaDutNpcDeepLdIqCurrent HumaDutNpcDeepLdIqEdge HumaDutNpcDeepLdSample HumaDutNpcDeepLdLine
 HumaDutWbRobRetained.
Import ReadZero NpcDeepLdIqLayout NpcDeepLdIqReady NpcDeepLdIqStage NpcDeepLdIqStay WbRobRetained
 NpcDeepLdIqEdge.
From Huma Require Import HumaDutPipelineLoadAgField HumaDutNpcDeepLdIqHistory.
From Huma Require Import HumaDutBus HumaDutGprOpIqPacket HumaDutMatchExtract HumaDutStqWrite
 HumaDutReclaim HumaDutLoadCore HumaDutPc HumaDutPipelineLoadBusyIssue
 HumaDutPipelineLoadBusyEdge HumaDutPipelineLoadBusyBus HumaDutPipelineLoadBusyMask.
From Huma Require Import HumaDutPipelineLoadBusyHistory HumaDutPipelineLoadBusyPort
 HumaDutNpcDeepLdIqWakeRules HumaDutStqFastTypeQBWakeDemand HumaDutStqFastTypeQBWakeBus
 HumaDutNpcDeepLdIqTree HumaDutNpcDeepLdIqRoute HumaDutNpcDeepLdIqOrigin HumaDutPipelineLoadAgDecode
 HumaDutNpcDeepSrcFlow HumaDutCsrPathIqRs1.
Module PipelineLoadBusyLaunch.
Import Bus LoadLogic PipelineLoadBusyHistory NpcDeepLdIqWakeRules.
Import PipelineLoadAgDecode.
Lemma earlier env s t m k:routed env s t m k -> (S t<k)%nat.
Proof. intros (l&_&(i&[T _]&_)&_);lia. Qed.
Lemma exposed init env s t m k :
 DutTrace.legal init env s k -> (m<8)%nat -> routed env s t m k ->
 NpcDeepSrcFlow.wb NpcDeepSrcFlow.Src (fst(s t)) m=1 ->
 let st:=fst(s(S t)) in let a:=word st (source false m) in
 ((StqFastTypeQBWakeDemand.old st (entry false m)=false /\
  (StqFastTypeQBWakeDemand.asleep st a=false \/ LoadLogic.flag st (ReadZero.id (StqFastTypeQBWakeDemand.pulse (entry false m)))=true)) \/
  exists q,(S t<=q<k)%nat /\ StqFastTypeQBWakeBus.awakened (fst(s q)) a=true).
Proof.
 intros L M (l&O&(i&W&X&P&_)&Run) U st a.
 pose proof (proj1 W) as T. pose proof (proj1 (proj2 W)) as I.
 pose proof (prefix _ _ _ _ (S t) L ltac:(lia)) as Lt.
 destruct (Frame.at_edge _ _ _ _ L) as [d H]. destruct (Frame.at_edge _ _ _ _ Lt) as [e J].
 pose proof (proj1 O) as B. fold st in O,X,J.
 destruct (PipelineLoadAgDecode.pins m M) as (_&_&D&F).
 pose proof (proj1 (NpcDeepLdIqTree.wires _ M)) as Width.
 pose proof (NpcDeepLdIqRoute.forwarded _ _ J _ _ M O) as Y.
 assert (ET:word st (id (PipelineLoadBusyPort.src l))=word st (NpcDeepLdIqRoute.port l))
   by (do 6 (destruct l;[reflexivity|]);lia).
 assert (Tag:dispatched s t l=a).
 { unfold dispatched. fold st. rewrite (NpcDeepLdIqOrigin.port _ B),Y.
   change StqWrite.cut with MatchExtract.cut.
   rewrite (NpcDeepLdIqTree.extract _ _ 154 7 _ _ (NpcDeepLdIqTree.well_bus _ M) ltac:(lia) ltac:(lia) ltac:(lia) D).
   change (StqWrite.cut a 0 7=a). rewrite StqWrite.cut_zero by lia. apply Z.mod_small.
   exact (proj1 (PhysicalPc.get e st J (source false m) 7 848 (886+35*m)
    ltac:(do 8 (destruct m;[vm_compute;auto|]);lia))). }
 destruct (proj2 (history _ _ _ _ _ _ _ L B W X Run) (open_row _ _ _ H I P)) as [R|(q&Q&G)].
 2:{right. exists q. split;[lia|rewrite Tag in G;exact G]. }
 pose proof (PipelineLoadBusyMask.chosen _ _ _ _ J I B X R) as C.
 pose proof (PipelineLoadBusyPort.ask _ _ _ J B C) as A. cbv zeta in A.
 unfold dispatched in Tag. fold st in Tag. rewrite (NpcDeepLdIqOrigin.port _ B) in Tag.
 rewrite ET,Tag,Y,<- !Reclaim.extract in A by lia.
 assert (Busy:MatchExtract.seek (NpcDeepLdIqTree.bus m) 125 1=Some (blocked false m,0))
   by (do 8 (destruct m;[reflexivity|]);lia).
 pose proof (NpcDeepLdIqTree.extract st _ 125 1 _ _ (NpcDeepLdIqTree.well_bus _ M) ltac:(lia) ltac:(lia) ltac:(lia) Busy) as D0.
 pose proof (NpcDeepLdIqTree.extract st _ 128 1 _ _ (NpcDeepLdIqTree.well_bus _ M) ltac:(lia) ltac:(lia) ltac:(lia) F) as E0.
 assert (En:NpcDeepSrcFlow.rb NpcDeepSrcFlow.Src st m=1)
  by (unfold st;rewrite (NpcDeepSrcFlow.latchR _ _ _ _ _ NpcDeepSrcFlow.Src Lt M);exact U).
 destruct (A (proj2 (Z.eqb_eq _ _) (eq_trans E0 En))) as [N|N].
 2:{right. exists (S t). split;[lia|exact N]. }
 left. apply (enabled _ _ false m J M).
 - assert (E:id (StqFastTypeQBWakeDemand.src2 (entry false m))=NpcDeepSrcFlow.ren NpcDeepSrcFlow.Src m)
     by (do 8 (destruct m;[reflexivity|]);lia).
   unfold LoadLogic.flag. rewrite E. apply Z.eqb_eq.
   change (StqWrite.cut (word st (NpcDeepSrcFlow.ren NpcDeepSrcFlow.Src m)) 0 1=1) in En.
   rewrite StqWrite.cut_zero in En by lia. rewrite Z.mod_small in En;[exact En|].
   exact (proj1 (PhysicalPc.get e st J (NpcDeepSrcFlow.ren NpcDeepSrcFlow.Src m) 1 848 (883+35*m)
    ltac:(do 8 (destruct m;[vm_compute;auto|]);lia))).
 - unfold LoadLogic.flag.
   change ((StqWrite.cut (NpcDeepLdIqTree.contents st (NpcDeepLdIqTree.bus m)) 125 1=?1)=false) in N.
   change StqWrite.cut with MatchExtract.cut in N. rewrite D0 in N.
   change ((StqWrite.cut (word st (blocked false m)) 0 1=?1)=false) in N.
   rewrite StqWrite.cut_zero in N by lia. rewrite Z.mod_small in N;[exact N|].
   destruct (NpcDeepLdIqWakeRules.pins false _ M) as (V&_&_&_&_&_&_&_&_&_&_&Y0).
   rewrite <-V. exact (proj1 (PhysicalPc.get e st J _ _ _ _ (width_of _ _ _ Y0))).
Qed.
End PipelineLoadBusyLaunch.
