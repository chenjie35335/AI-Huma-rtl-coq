From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutRetire.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import Bus LoadLogic ReadZero.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchExtract HumaDutMatchTree
 HumaDutMatchFtqLogic HumaDutStqWrite.

From Huma Require Import HumaDutNpcDeepIqLayout HumaDutNpcDeepIqStage HumaDutGprOpIqPacket.

From Huma Require Import HumaDutCsrPathIqSrcFf.
From Huma Require Import HumaDutPipelineBranchFields HumaDutCsrPathIqSrc HumaDutNpcDeepIqHistory
 HumaDutNpcDeepIqActive HumaDutNpcDeepIqRead HumaDutNpcDeepIqWrite HumaDutNpcDeepIqRoute
 HumaDutPipelineIssue HumaDutRobDoneIssueData HumaDutNpcDeepIqTree HumaDutNpcDeepSrcPins
 HumaDutCsrPathIqRs1 HumaDutStqFastTypeQBDTag.
From Huma Require Import HumaDutGprIqMask HumaDutPipelineBranchRead
 HumaDutPipelineBruBusyEdge HumaDutPipelineBruBusyBus HumaDutPipelineBruBusyIssue.
From Huma Require Import HumaDutPipelineBruBusyHistory HumaDutPipelineBruBusyPort
 HumaDutNpcDeepLdIqWakeRules HumaDutStqFastTypeQBWakeDemand HumaDutPipelineBusyDual
 HumaDutPipelineBruBusyMask HumaDutReclaim HumaDutPipelineBranchPorts.
Module PipelineBruBusyLaunch.
Import MatchTree MatchExtract NpcDeepIqLayout CsrPathIqSrcFf WbRobRetained
 NpcDeepLdIqWakeRules StqFastTypeQBWakeDemand.
Lemma fields b m : (m<8)%nat ->
 let g:=NpcDeepIqTree.bus m in let a:=NpcDeepLdIqWakeRules.entry b m in
 seek g (if b then 147 else 154) 7=Some (NpcDeepLdIqWakeRules.source b m,0) /\
 seek g (if b then 124 else 125) 1=Some (blocked b m,0).
Proof. intro M. destruct b;do 8 (destruct m;[vm_compute;repeat split;reflexivity|]);lia. Qed.
Lemma selected st g n l:GprIqMask.owner st g n l -> pick st 1 (g l)=1.
Proof. intros [P R]. rewrite (R l P),Nat.eqb_refl. reflexivity. Qed.
Lemma exposed (b:bool) init env s t m k l :
 DutTrace.legal init env s k ->
 (forall q,(S t<=q<k)%nat -> flag (fst(s q)) PhysicalGuard.running=true) ->
 NpcDeepIqHistory.path s t m k l ->
 cut (PipelineBranchPorts.packet (fst(s k)) l) (if b then 124 else 125) 1=1 ->
 flag (fst(s(S t))) (id (src2 (NpcDeepLdIqWakeRules.entry b m)))=true ->
 PipelineBusyDual.exposed b s t m k.
Proof.
 intros L Run Path U Raw.
 pose proof (PipelineBranchRead.arrived _ _ _ _ _ _ _ L Run Path (if b then En2 else En1)) as En.
 destruct Path as (i&p&W&M&O&X&Take).
 pose proof (proj1 W) as T. pose proof (proj1 (proj2 W)) as I.
 pose proof (prefix _ _ _ _ (S t) L ltac:(lia)) as Lt.
 destruct (Frame.at_edge _ _ _ _ L) as [d H]. destruct (Frame.at_edge _ _ _ _ Lt) as [e J].
 pose proof (proj1 O) as B. set (st:=fst(s(S t))) in *.
 pose proof (PipelineBruBusyIssue.issued b _ _ _ _ H (NpcDeepIqHistory.idxBound l) I (selected _ _ _ _ Take)) as R.
 destruct (proj2 (PipelineBruBusyHistory.history b _ _ _ _ _ _ _ L W X Run) R) as [A|(q&Q&G)].
 2:{ right. exists q. split;[lia|].
   unfold PipelineBruBusyHistory.dispatched in G. fold st in G.
   rewrite (NpcDeepIqHistory.port_eq _ B),(NpcDeepIqRoute.forwarded _ _ J _ _ M O) in G.
   pose proof (PipelineBranchRead.wires e st m _ J M (fun _=>eq_refl)) as [G1 [G2 _]].
   rewrite GprOpIqPacket.high in G1,G2 by lia.
   destruct b;[replace (144+3) with 147 in G2 by reflexivity; rewrite G2 in G|replace (151+3) with 154 in G1 by reflexivity;rewrite G1 in G];exact G. }
 pose proof (PipelineBruBusyMask.chosen b _ _ _ _ J I B (selected _ _ _ _ X) A) as C.
 pose proof (PipelineBruBusyPort.ask b _ _ _ J B C) as D. cbv zeta in D.
 assert (ET:id (PipelineBruBusyPort.src b p)=NpcDeepIqRoute.port p)
   by (destruct b;do 5 (destruct p;[reflexivity|]);lia).
 rewrite ET,(NpcDeepIqRoute.forwarded _ _ J _ _ M O),<- !Reclaim.extract in D by (destruct b;lia).
 destruct (fields b m M) as [Ft Fb].
 destruct (NpcDeepLdIqWakeRules.pins b _ M) as (V&_&K&F&_&A0&_&_&_&_&_&Y).
 pose proof (NpcDeepIqTree.well_bus _ M) as G.
 assert (Tg:0<=word st (NpcDeepLdIqWakeRules.source b m)<2^7)
   by (rewrite <-K;exact (proj1 (PhysicalPc.get _ _ J _ _ _ _ A0))).
 assert (Bg:0<=word st (blocked b m)<2^1)
   by (rewrite <-V;exact (proj1 (PhysicalPc.get _ _ J _ _ _ _ (width_of _ _ _ Y)))).
 pose proof (proj1 (PhysicalPc.get _ _ J _ _ _ _ F)) as Eg.
 assert (U0:cut (contents st (NpcDeepIqTree.bus m)) (if b then 127 else 128) 1=1).
 { destruct b;cbn [start width] in En;rewrite GprOpIqPacket.high in En by lia;exact (eq_trans (eq_sym En) U). }
 pose proof U0 as U1.
 set (w:=contents st (NpcDeepIqTree.bus m)) in *.
 change ((cut w (if b then 127 else 128) 1=?1)=true -> (cut w (if b then 124 else 125) 1=?1)=false \/ PipelineBruBusyBus.awakened st (cut w (if b then 147 else 154) 7)=true) in D.
 unfold w in D.
 rewrite (MatchExtract.full _ _ _ (if b then 147 else 154) 7 _ J G ltac:(destruct b;lia) ltac:(lia)
    ltac:(rewrite (proj1 (NpcDeepIqTree.wires _ M));destruct b;lia) Ft Tg),
   (MatchExtract.full _ _ _ (if b then 124 else 125) 1 _ J G ltac:(destruct b;lia) ltac:(lia)
    ltac:(rewrite (proj1 (NpcDeepIqTree.wires _ M));destruct b;lia) Fb Bg) in D.
 destruct (D (proj2 (Z.eqb_eq _ _) U1)) as [N|N].
 - left. exact (enabled _ _ b m J M Raw N).
 - right. exists (S t). split;[lia|exact N].
Qed.
End PipelineBruBusyLaunch.
