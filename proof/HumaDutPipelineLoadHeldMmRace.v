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
From Huma Require Import HumaDutPipelineLoadHeldMmUncStart HumaDutPipelineLoadHeldMmUncRoute.
From Huma Require Import HumaDutPipelineLoadHeldMmGap HumaDutPipelineLoadHeldMmControl HumaDutPipelineLoadHeldMmIndex HumaDutPipelineLoadHeldMmAg.
From Huma Require Import HumaDutPipelineLoadHeldMmUnc HumaDutPipelineLoadHeldMmUncEdge HumaDutEdge HumaDutLdOwnerUpdate HumaDutPipelineLoadHeldMmUncFinal.
From Huma Require Import HumaDutPipelineLoadHeldMmWait.
From Huma Require Import HumaDutPipelineLoadHeldMmSame HumaDutPipelineLoadHeldWindow HumaDutNpcDeepLdIqLsuBack HumaDutNpcDeepLdAg.
Module PipelineLoadHeldMmRace.
Import PipelineLoadHeldMmSplit PipelineLoadHeldMmHistory PipelineLoadHeldMmOwner PipelineLoadHeldMmUncRoute
 PipelineLoadHeldMmReduce PipelineLoadHeldMmLdq PipelineLoadHeldMmAxi PipelinePeripheral.
Lemma scan (b:nat->bool) (a n:nat):
 (exists i,(a<=i<n)%nat /\ b i=true) \/ (forall i,(a<=i<n)%nat -> b i=false).
Proof.
 induction n as [|n IH];[right;intros;lia|].
 destruct IH as [[i [I B]]|Y];[left;exists i;split;[lia|exact B]|].
 destruct (le_lt_dec a n);[|right;intros;lia].
 destruct (b n) eqn:X;[left;exists n;split;[lia|exact X]|].
 right. intros i I. destruct (Nat.eq_dec i n) as [->|D];[exact X|apply Y;lia].
Qed.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let n:=ExLoadRetire.robno old i.
Let op:=LoadHistory.key x.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Definition race u t v q:=
 (exists r,(u<r<t)%nat /\ flag (fst(s r)) 157114=true) \/
 (exists r,(v<=r<t-1)%nat /\ LdOwnerUpdate.allocated (fst(s r)) q=true).
Lemma exclude k b t:ExLoadLast.final s j n k b ->
 source s k (ExLoadAgIssue.slot (fst(s k)) b) t ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in
 forall u v, ~PipelineLoadHeldMmSame.kept s u t v k q -> race u t v q.
Proof.
 intros Fin [_ S0] q u v J.
 destruct (scan (fun r=>flag (fst(s r)) 157114) (S u) t) as [X|F];[left;exact X|].
 destruct (scan (fun r=>LdOwnerUpdate.allocated (fst(s r)) q) v (t-1)%nat) as [X|A];[right;exact X|].
 exfalso. apply J. split;[exact F|]. intros r R.
 destruct (lt_dec r (t-1)) as [B|B];[apply A;lia|].
 pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(destruct Fin;lia)) as M.
 pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ M (proj1 (proj2 Fin)))) as Q.
 pose proof (WbRobRetained.prefix _ _ _ _ (S r) M ltac:(lia)) as Mt.
 refine (NpcDeepLdIqLsuBack.fresh _ _ _ _ _ Mt (StqFastTypeQNoA.plain _ _ _ _ Mt _) Q _).
 - intros a m T;apply N0;destruct Fin;lia.
 - destruct (Frame.at_edge _ _ _ _ Mt) as [d H].
   assert (G:PipelineLoadWordMux.device (fst(s(S r))) q=true -> NpcDeepLdAg.sent (fst(s(S r))) q=true).
   { intro D. pose proof (PipelineLoadDevicePort.active _ _ q H Q D) as U.
     unfold NpcDeepLdAg.sent,NpcDeepLdState.busy. unfold NpcDeepLdKeep.state in U. rewrite U. reflexivity. }
   unfold q in *. destruct (PipelineLoadWordMux.device (fst(s k)) _) eqn:D.
   + apply G. replace (S r) with k by lia. exact D.
   + destruct S0 as [[Z [_ O]] Y]. destruct (Nat.eq_dec (S r) t) as [Eq|D0].
     * apply G. rewrite Eq. exact Y.
     * apply PipelineLoadHeldWindow.sent. apply O;lia.
Qed.
Definition remaining:=op<>8195 -> bitSlice x 7 12<>0 ->
 forall k b,ExLoadLast.final s j n k b -> let q:=ExLoadAgIssue.slot (fst(s k)) b in
 forall t,source s k q t -> let p:=(t-2)%nat in let d:=fst(s p) in
 flag d 194014=false -> flag d 271549=false -> forall u,issue s u p ->
 forall v,last s u v -> race u t v q -> let f:=PipelineLoadHeldMmUncFinal.field s v in
 narrow op f=false -> op<>3+4096*f -> valid op (convert f (word d 268488)).
Theorem exact:PipelineLoadHeldMmSame.remaining env s j <-> remaining.
Proof.
 split;intros C O Z k b Fin q t S0 p d A W u I v V Y f R D;
 refine (C O Z k b Fin t S0 A W u I v V _ R D).
 - intros [X U]. destruct Y as [(r&T&G)|(r&T&G)].
   + rewrite (X r T) in G. discriminate.
   + assert (J:(t<=k)%nat).
     { destruct S0 as [_ S0]. destruct (PipelineLoadWordMux.device _ _);[lia|destruct S0 as [[T0 _] _];lia]. }
     unfold q in G. rewrite (U r ltac:(lia)) in G. discriminate.
 - exact (exclude _ _ _ Fin S0 u v Y).
Qed.
End Report.
End PipelineLoadHeldMmRace.
