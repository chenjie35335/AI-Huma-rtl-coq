From Huma Require Import HumaDutResultCheck.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaNative HumaDutBus HumaDutPack HumaDutLdOwnerPins HumaDutExLoadAgPins
 HumaDutExLoadArray.
Import ReadZero Bus Pack LdOwnerPins ExLoadAgPins.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.
From Huma Require Import HumaDutNpcDeepLdWires HumaDutNpcDeepLdEval HumaDutNpcBankCheck.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutExLoadBank HumaDutReadBank HumaDutNpcDeepLdIqLsuResult.

From Huma Require Import HumaDutNpcDeepLdIqLsuDataPins HumaDutNpcDeepLdIqLsuDataGate HumaDutExLoadMux.
From Huma Require Import HumaDutNpcDeepLdIqLsuBank HumaDutNpcDeepLdEligible HumaDutPipelineLoadWordMux
 HumaDutGuard HumaDutLoadCore HumaDutNpcDeepLdKeep HumaDutLdOwnerRead.
From Huma Require Import HumaDutNpcDeepLdResponse HumaDutNpcDeepLdMask HumaDutNpcDeepLdWrite
 HumaDutNpcDeepLdIqLsuClean HumaDutPipelineLoadChannel HumaDutExLoadQueue
 HumaDutTrace HumaDutWbRobRetained HumaDutExLoadAgIssue HumaDutExLoadLast.
From Huma Require Import HumaDutNpcDeepLdIqS2Record HumaDutInput HumaDutRetire HumaDutMatchDecodeBus
 HumaDutExLoadResponse HumaDutReadRoute HumaDutPipelineLoadDevicePort HumaDutNpcDeepLdWindow HumaDutNpcDeepLdState.
From Huma Require Import HumaDutEdge HumaNative HumaDutSelect. 
Import LoadLogic ExLoadMux NpcDeepLdEval NpcBankCheck Select.
From Huma Require Import HumaDutPipelineLoadHeldMmClock HumaDutPipelineLoadHeldMmFlag
 HumaDutPipelineLoadHeldMmCtl HumaDutPipelineLoadHeldMmAxi HumaDutPipelineLoadHeldMmPm
 HumaDutPipelinePeripheral HumaDutLoadHistory HumaDutGprOrigin HumaDutGprOriginMatch
 HumaDutSlots HumaDutPipelineLoadBoundary HumaDutExMulProduct HumaDutPipelineLoadExtract.
From Huma Require Import HumaDutPipelineLoadHeldMmFinal HumaDutPipelineLoadSplit
 HumaDutPipelineLoadHeldWindow HumaDutPipelineLoadHeldAutomatic HumaDutExLoadRetire.
From Huma Require Import HumaDutPipelineLoadHeldMmSplit HumaDutPipelineLoadHeldMmHistory
 HumaDutPipelineLoadHeldMmGates HumaDutPipelineLoadHeldMmReq HumaDutPipelineLoadHeldMmExact
 HumaDutExLoadPort HumaDutExLoadMeta HumaDutExLoadArray HumaDutExLoadAgUpdate HumaDutExLoadAgHistory
 HumaDutExLoadAgFinal HumaDutLoadHistory HumaDutPipelineLoadField HumaDutPipelinePulseFinal
 HumaDutPriority HumaDutStqFastTypeQNoA HumaDutLdEnable HumaDutLdOwnerHistory HumaDutStore.
From Huma Require Import HumaDutPipelineLoadHeldMmOwner HumaDutPipelineLoadHeldMmReduce
 HumaDutPipelineLoadHeldMmLdq HumaDutCapture HumaDutNpcDeepLdIqLsuSticky.
Import NativeStore PipelineLoadHeldMmReq.
From Huma Require Import HumaDutPipelineLoadHeldMmBusy HumaDutPipelineLoadHeldMmDone HumaDutPipelineLoadHeldMmUnc.
From Huma Require Import HumaDutPipelineLoadHeldMmQuiet HumaDutPipelineLoadHeldMmEnv.
Module PipelineLoadHeldMmTimeout.
Import PipelineLoadHeldMmHistory PipelineLoadHeldMmQuiet.
Lemma interval init env s p u:DutTrace.legal init env s p -> flag (fst(s p)) 271544=true ->
 issue s u p -> forall r,(u<=r<p)%nat ->
 MatchDecodeBus.powered (env r)=true /\ flag (fst(s r)) 280530=false.
Proof.
 induction p as [|p IH];intros L B [P [A W]] r T;[lia|].
 pose proof (DutEdge.previous _ _ _ _ L) as M.
 pose proof (NpcDeepLdIqS2Record.transfer _ _ _ _ _ 1 L ltac:(lia)
   (proj1 (proj2 PipelineLoadHeldMmHistory.checked))) as X.
 change (word (fst(s(S p))) 271544=if MatchDecodeBus.powered (env p) then word (fst(s p)) 280529 else 0) in X.
 unfold flag in B. rewrite X in B. destruct (MatchDecodeBus.powered (env p)) eqn:R;[|discriminate B].
 destruct (Frame.at_edge _ _ _ _ M) as [d H].
 destruct (Nat.eq_dec p r) as [->|D].
 - split;[exact R|]. destruct (flag (fst(s r)) 280530) eqn:V;[|reflexivity].
   destruct (stopped _ _ _ _ M V) as [F Y].
   destruct (Nat.eq_dec u r) as [->|K];[rewrite A in F;discriminate|].
   pose proof (proj1 (PipelineLoadHeldMmEnv.pins _ _ _ _ M)) as J.
   rewrite (W r ltac:(lia)) in J. change (flag (fst(s r)) 194014=false) in J.
   destruct (Y J) as [Z G]. rewrite (pending _ _ _ _ M B F J Z) in G. discriminate.
 - destruct (PipelineLoadHeldMmBusy.selected _ _ _ _ M B) as [U|U].
   + pose proof (proj1 (proj2 (PipelineLoadHeldMmGates.gates _ _ H)) U) as F.
     rewrite (W p ltac:(lia)) in F. discriminate F.
   + refine (IH M U _ r ltac:(lia)). split;[lia|split;[exact A|intros;apply W;lia]].
Qed.
Lemma quiet init env s p u:DutTrace.legal init env s (S(S p)) ->
 flag (fst(s(S(S p)))) 268369=true -> flag (fst(s p)) 194014=false ->
 issue s u p -> forall r,(u<r<S(S p))%nat ->
 MatchDecodeBus.powered (env (r-1)%nat)=true /\ flag (fst(s r)) 268369=false.
Proof.
 intros L F A I r T. pose proof (DutEdge.previous _ _ _ _ L) as M.
 pose proof (DutEdge.previous _ _ _ _ M) as N.
 destruct (Frame.at_edge _ _ _ _ N) as [d H].
 pose proof (proj1 (PipelineLoadHeldMmClock.stages _ _ _ _ L F)) as S0.
 pose proof (proj1 (PipelineLoadHeldMmGates.gates _ _ H) (PipelineLoadHeldMmDone.selected _ _ _ _ N S0 A)) as B.
 pose proof (interval _ _ _ _ _ N B I) as Y.
 destruct PipelineLoadHeldMmClock.checked as [_ [C [_ D]]].
 pose proof (NpcDeepLdIqS2Record.transfer _ _ _ _ _ 1 L ltac:(lia) C) as X.
 pose proof (NpcDeepLdIqS2Record.transfer _ _ _ _ _ 1 M ltac:(lia) D) as W.
 change (word (fst(s(S(S p)))) 268369=if MatchDecodeBus.powered (env (S p)) then word (fst(s(S p))) 271547 else 0) in X.
 change (word (fst(s(S p))) 271547=if MatchDecodeBus.powered (env p) then word (fst(s p)) 280530 else 0) in W.
 unfold flag in F. rewrite X in F. destruct (MatchDecodeBus.powered (env (S p)));[|discriminate F].
 rewrite W in F. destruct (MatchDecodeBus.powered (env p)) eqn:V;[|discriminate F].
 destruct r as [|r];[lia|]. replace (S r-1)%nat with r by lia. split.
 - destruct (Nat.eq_dec r p) as [->|K];[exact V|exact (proj1 (Y r ltac:(lia)))].
 - pose proof (WbRobRetained.prefix _ _ _ _ (S r) L ltac:(lia)) as R.
   destruct (Nat.eq_dec r u) as [->|K].
   + destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ R)) as [g G].
     pose proof (NpcDeepLdIqS2Record.transfer _ _ _ _ _ 1 R ltac:(lia) C) as U.
     change (word (fst(s(S u))) 268369=if MatchDecodeBus.powered (env u) then word (fst(s u)) 271547 else 0) in U.
     unfold flag. rewrite U. destruct (MatchDecodeBus.powered (env u));[exact (not_prev _ _ G (proj1 (proj2 I)))|reflexivity].
   + destruct r as [|r];[lia|]. destruct (flag (fst(s(S(S r)))) 268369) eqn:E;[|reflexivity].
     pose proof (proj1 (PipelineLoadHeldMmClock.stages _ _ _ _ R E)) as Z.
     rewrite (proj2 (Y r ltac:(lia))) in Z. discriminate.
Qed.
End PipelineLoadHeldMmTimeout.
