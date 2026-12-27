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
 HumaDutPipelineLoadHeldMmGates HumaDutPipelineLoadHeldMmReq.
Module PipelineLoadHeldMmExact.
Import PipelineLoadHeldMmSplit PipelineLoadHeldMmHistory PipelineLoadHeldMmReq PipelineLoadHeldMmAxi PipelinePeripheral.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let n:=ExLoadRetire.robno old i.
Hypothesis L:DutTrace.legal init env s (S j).
Let op:=LoadHistory.key x.
Definition boundary p:=
 let d:=fst(s p) in
 if flag d 194014 then flag d 157125=false -> valid op (word (env p) 10)
 else flag d 271549=false -> forall u,issue s u p ->
 let f:=code (fst(s u)) in op<>3+4096*f -> valid op (convert f (word d 268488)).
Definition checks:=bitSlice x 7 12<>0 -> forall k b,ExLoadLast.final s j n k b ->
 forall t,source s k (ExLoadAgIssue.slot (fst(s k)) b) t -> boundary (t-2)%nat.
Lemma unique p a b:DutTrace.legal init env s p -> issue s a p -> issue s b p -> a=b.
Proof.
 intros M [A [U G]] [B [V H]].
 assert (Acc:forall r,(r<p)%nat -> flag (fst(s r)) 194016=true -> flag (fst(s r)) 194012=true).
 { intros r R. destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ r M ltac:(lia))) as [d T].
   exact (proj1 (proj2 (PipelineLoadHeldMmGates.gates _ _ T))). }
 destruct (Nat.lt_trichotomy a b) as [D|[D|D]];[|exact D|].
 - pose proof (G b ltac:(lia)) as X. rewrite (Acc _ B V) in X. discriminate X.
 - pose proof (H a ltac:(lia)) as X. rewrite (Acc _ A U) in X. discriminate X.
Qed.
Lemma origin p:DutTrace.legal init env s (S(S p)) -> flag (fst(s(S(S p)))) 268369=true ->
 flag (fst(s p)) 194014=false -> flag (fst(s p)) 271549=false ->
 exists u,issue s u p /\ word (fst(s p)) 271545=code (fst(s u)).
Proof.
 intros M F A W. destruct (PipelineLoadHeldMmHistory.read _ _ _ _ M F A W) as [u [I [R T]]].
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ u M ltac:(destruct I;lia))) as [d H].
 exists u. split;[exact I|]. rewrite T. exact (actual _ _ H (proj1 (proj2 I)) R).
Qed.
Lemma device t q:DutTrace.legal init env s t -> (0<t)%nat -> 0<=q<64 ->
 PipelineLoadWordMux.device (fst(s t)) q=true ->
 (PipelineLoadHeldMmFinal.check env s j t <-> boundary (t-2)%nat).
Proof.
 intros M P Q D. destruct t as [|p];[lia|].
 destruct (Frame.at_edge _ _ _ _ M) as [d H].
 pose proof (PipelineLoadDevicePort.active _ _ _ H Q D) as V.
 assert (R:NpcDeepLdWindow.present s q (S p)=true).
 { unfold NpcDeepLdWindow.present,NpcDeepLdState.busy. unfold NpcDeepLdKeep.state in V. rewrite V. reflexivity. }
 pose proof (proj1 (NpcDeepLdWindow.powered _ _ _ _ q M Q R)) as T.
 destruct p as [|p];[lia|].
 pose proof (PipelineLoadHeldMmFlag.held _ _ _ H Q D) as F.
 unfold PipelineLoadHeldMmFinal.check,PipelineLoadHeldMmFinal.boundary,boundary. cbv zeta.
 replace (S(S p)-2)%nat with p by lia. fold i x op.
 destruct (flag (fst(s p)) 194014) eqn:A;[reflexivity|].
 split;intros C W;destruct (origin _ M F A W) as [u [U B]].
 - intros v I. rewrite (unique p v u (DutEdge.previous _ _ _ _ (DutEdge.previous _ _ _ _ M)) I U).
   specialize (C W). rewrite B in C. exact C.
 - rewrite B. exact (C W u U).
Qed.
Lemma per k b t:ExLoadLast.final s j n k b ->
 source s k (ExLoadAgIssue.slot (fst(s k)) b) t ->
 (PipelineLoadHeldMmFinal.check env s j t <-> boundary (t-2)%nat).
Proof.
 intros Fin [_ S0].
 pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(destruct Fin;lia)) as M.
 pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ M (proj1 (proj2 Fin)))) as Q.
 assert (P:(0<k)%nat).
 { destruct k as [|p];[pose proof (proj1 (proj1 (proj2 Fin))) as X;rewrite (ExLoadLast.reset_zero _ _ _ M) in X;discriminate X|lia]. }
 destruct (PipelineLoadWordMux.device _ _) eqn:D.
 - subst t. exact (device _ _ M P Q D).
 - destruct S0 as [[T _] A]. exact (device _ _ (WbRobRetained.prefix _ _ _ _ t M ltac:(lia)) ltac:(lia) Q A).
Qed.
Theorem exact:PipelineLoadSplit.device_checks env s j <-> checks.
Proof.
 rewrite (PipelineLoadHeldMmSplit.exact _ _ _ _ L).
 split;intros F Z k b Fin t O.
 - exact (proj1 (per _ _ _ Fin O) (F Z k b Fin t O)).
 - exact (proj2 (per _ _ _ Fin O) (F Z k b Fin t O)).
Qed.
End Report.
End PipelineLoadHeldMmExact.
