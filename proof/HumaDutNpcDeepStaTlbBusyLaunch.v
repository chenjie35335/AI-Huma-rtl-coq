From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.
Import Bus.

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutMatchPipeEdge HumaDutStq.

From Huma Require Import HumaDutStqFastTypeAmoTree HumaDutStqFastTypeAmoBus.
Import StqFastTypeAmoTree.
Module B165 := StqFastTypeAmoBus.
From Huma Require Import HumaDutStqFastTypeAmoSlots HumaDutStqFastTypeAmoWrite
 HumaDutStqFastTypeAmoCause.

From Huma Require Import HumaDutStqFastTypeAmoEdge HumaDutStqFastTypeAmoCompact
 HumaDutStqFastTypeAmoIssue.

From Huma Require Import HumaDutStqFastTypeQBWidthGate.

From Huma Require Import HumaDutStqFastTypeQBWidthRow HumaDutStqStaStage HumaDutStq.
From Huma Require Import HumaDutNpcDeepStaTlbDispRow HumaDutStqFastTypeQBWidthHistory
 HumaDutStqFastTypeQBWidthUnique HumaDutStqFastTypeQBWidthOneHot HumaDutStqStaReg
 HumaDutMatchDiagTrace HumaDutStqWrite HumaDutMatchPath.
From Huma Require Import HumaDutNpcDeepStaTlbDispDecode HumaDutNpcDeepStaTlbDispSent
 HumaDutNpcDeepStaTlbDispHistory HumaDutStqFastTypeQOrigin HumaDutStqFastTypeQBWidthOrigin
 HumaDutStqFastTypeQBPayload HumaDutCsrPathFlow HumaDutGprOrigin HumaDutGprOriginMatch HumaDutPc HumaDutBus.
Import Bus.
From Huma Require Import HumaDutNpcDeepStaTlbRsHistory HumaDutNpcDeepStaTlbRsSent
 HumaDutNpcDeepSrcFlow HumaDutCsrPathIqRs1.
From Huma Require Import HumaDutNpcDeepStaTlbRsNames HumaDutNpcDeepStaTlbRsRow HumaDutNpcDeepStaTlbBusyBus HumaDutNpcDeepStaTlbBusyEdge.
From Huma Require Import HumaDutNpcDeepStaTlbBusyHistory HumaDutNpcDeepStaTlbBusyIssue
 HumaDutNpcDeepStaTlbBusyCompact HumaDutStqFastTypeQBWakeDemand HumaDutNpcDeepLdIqWakeRules HumaDutStqFastTypeQBWakeBus HumaDutMatchExtract HumaDutLoadCore HumaDutReadZero.
Module NpcDeepStaTlbBusyLaunch.
Import StqFastTypeAmoSlots StqFastTypeQBWidthHistory NpcDeepLdIqWakeRules.
Lemma exposed init env s t b k p :
 DutTrace.legal init env s k -> StqStaStage.member_port p ->
 routed env s k p t b -> StqFastTypeQOrigin.kind (fst(s(S t))) b=6 ->
 let st:=fst(s(S t)) in let a:=word st (source false b) in
 ((StqFastTypeQBWakeDemand.old st (entry false b)=false /\
  (StqFastTypeQBWakeDemand.asleep st a=false \/ LoadLogic.flag st (ReadZero.id (StqFastTypeQBWakeDemand.pulse (entry false b)))=true)) \/
  exists q,(S t<=q<k)%nat /\ StqFastTypeQBWakeBus.awakened (fst(s q)) a=true).
Proof.
 intros L P (i&I&R&W) K st a.
 pose proof W as [[T _] [M D]].
 pose proof (MatchPath.earlier _ _ _ _ (S t) L ltac:(lia)) as Lt.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (Frame.at_edge _ _ _ _ Lt) as [e J].
 pose proof (proj1 (StqFastTypeAmoCause.index _ P)) as B.
 pose proof (NpcDeepStaTlbBusyIssue.issued _ _ _ _ H B I R) as G.
 destruct (NpcDeepStaTlbBusyHistory.reason _ _ _ _ _ _ _ L I W G) as [A|(q&Q&Y)].
 2:{ right;exists q;split;[lia|exact Y]. }
 assert (E:NpcDeepSrcFlow.rb NpcDeepSrcFlow.Src st b=1).
 { unfold st. rewrite (NpcDeepSrcFlow.latchR _ _ _ _ _ NpcDeepSrcFlow.Src Lt M).
   exact (NpcDeepStaTlbRsSent.sent _ _ _ _ _ Lt M K). }
 destruct (NpcDeepStaTlbBusyCompact.gate _ _ _ _ J I M D E A) as [F|F].
 2:{ right;exists (S t);split;[lia|exact F]. }
 left. refine (enabled e st false b J M _ F).
 assert (U:ReadZero.id (StqFastTypeQBWakeDemand.src2 (entry false b))=NpcDeepSrcFlow.ren NpcDeepSrcFlow.Src b)
 by (do 8 (destruct b;[reflexivity|]);lia).
 unfold LoadLogic.flag. rewrite U. apply Z.eqb_eq.
 change (StqWrite.cut (word st (NpcDeepSrcFlow.ren NpcDeepSrcFlow.Src b)) 0 1=1) in E.
 rewrite StqWrite.cut_zero in E by lia. rewrite Z.mod_small in E;[exact E|].
 exact (proj1 (PhysicalPc.get e st J (NpcDeepSrcFlow.ren NpcDeepSrcFlow.Src b) 1 848 (883+35*b)
  ltac:(do 8 (destruct b;[vm_compute;auto|]);lia))).
Qed.
End NpcDeepStaTlbBusyLaunch.
