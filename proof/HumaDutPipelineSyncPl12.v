From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutExLoadAgSelect HumaDutStq.

From Huma Require Import HumaDutNpcDeepLdIqLsuPairs.

From Huma Require Import HumaDutPipelineWritePriority.
From Huma Require Import HumaDutPipelineWriteWinner HumaDutPipelineOverlap HumaDutPipelineWriteDc
 HumaDutNpcDeepLdWires HumaDutNpcDeepLdEval HumaDutNpcBankCheck HumaDutLdOwnerRead.
Import NpcDeepLdIqLsuPairs PipelineWritePriority NpcBankCheck NpcDeepLdEval.
From Huma Require Import HumaDutPipelineWriteEpoch HumaDutPipelineWriteSelect HumaDutPipelineWriteState HumaDutNpcDeepLdKeep.

From Huma Require Import HumaDutTrace HumaDutEdge HumaDutStqFastTypeQPlain
 HumaDutNpcDeepLdIqLsuHasData HumaDutNpcDeepLdIqRpTarget HumaDutNpcDeepLdIqRpUnique
 HumaDutNpcDeepLdIqLsuBack HumaDutNpcDeepLdIqGuard HumaDutPipelineAgState
 HumaDutPipelineLoadPaForward HumaDutPipelineEpoch HumaDutNpcDeepLdFlush
 HumaDutNpcDeepLdGate HumaDutNpcDeepLdState HumaDutExLoadMux HumaDutExLoadAgUpdate
 HumaDutLdOwnerUpdate HumaDutPipelineSyncPl12Early HumaDutPipelineSyncPl12Select HumaDutPipelineSyncPl12Code.
Module PipelineSyncPl12.
Import NpcDeepLdKeep.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j i:nat) (q:Z).
Let st:=fst(s j).
Let aft:=fst(s(S j)).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis NA:StqFastTypeQPlain.no_atomic s (S j).
Hypothesis J:(1<j)%nat.
Hypothesis I:(14<=i<18)%nat.
Hypothesis Q:0<=q<64.
Hypothesis V:valid st i=true.
Hypothesis T:word st (NpcDeepLdIqLsuHasData.status i)=2.
Hypothesis A:address st i=q.
Hypothesis X:state st q<>0.
Lemma packet:state st q=2 /\ ~duplicate st i /\ PipelineSyncPl12Select.epoch st i=word st (LdOwnerRead.ff q 3).
Proof.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 assert (U:StqFastTypeQPlain.no_atomic s j) by (intros a b D;apply NA;lia).
 unfold st in *. destruct j as [|k];[lia|].
 pose proof (NpcDeepLdIqRpTarget.held _ _ _ _ _ P U ltac:(lia) I V) as [_ B].
 rewrite A in B. split;[tauto|]. split;[exact (NpcDeepLdIqRpUnique.direct _ _ _ _ _ P U ltac:(lia) I V)|].
 assert (Y:ReadZero.id (PipelineWriteEpoch.tag i)=PipelineEpoch.epoch i).
 { assert (E:i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) by lia.
   destruct E as [->|[->|[->| ->]]];reflexivity. }
 unfold PipelineSyncPl12Select.epoch. rewrite Y,(PipelineEpoch.fired _ _ _ _ _ P I),A. reflexivity.
Qed.
Theorem exact:state aft q=0 \/ state aft q=9.
Proof.
 destruct (Z.eq_dec (state aft q) 0) as [Eq|Nz];[left;exact Eq|].
 assert (B:NpcDeepLdState.busy aft q=true) by (change (negb (state aft q=?0)=true);rewrite negb_true_iff,Z.eqb_neq;exact Nz).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (ExLoadMux.frame _ _ _ _ P) as (d&H&R). fold st in H,R.
 destruct packet as (S0&N&E).
 pose proof (PipelineSyncPl12Code.fault _ _ _ _ _ P I V T) as Code.
 destruct (PipelineSyncPl12Select.match_request _ _ _ _ H Q I V A N E Code S0) as [F G].
 destruct (PipelineSyncPl12Early.early d st q H R Q S0 F G) as [D Z].
 assert (Ag:ExLoadAgUpdate.accepted st q=false).
 { destruct (ExLoadAgUpdate.accepted st q) eqn:Y;[|reflexivity].
   destruct (PipelineLoadPaForward.source_of _ _ H _ Q Y) as (a&U&K&W&_).
   pose proof (PipelineAgState.fresh _ _ _ _ _ L NA ltac:(lia) U K) as O. fold st in O.
   rewrite W,S0 in O. discriminate. }
 assert (Al:LdOwnerUpdate.allocated st q=false).
 { destruct (LdOwnerUpdate.allocated st q) eqn:Y;[|reflexivity].
   pose proof (proj1 (proj1 (NpcDeepLdIqLsuBack.guards _ _ _ _ L NA) j ltac:(lia)) q Q Y) as U.
   change (negb (state st q=?0)=false) in U. rewrite S0 in U. discriminate. }
 assert (Rp:NpcDeepLdFlush.replay st q=false).
 { destruct (NpcDeepLdFlush.replay st q) eqn:Y;[|reflexivity].
   pose proof (proj1 (NpcDeepLdFlush.replayed _ _ H _ Q Y)) as U.
   change (state st q=5) in U. rewrite S0 in U. discriminate. }
 pose proof (proj2 (NpcDeepLdState.step _ _ _ _ _ L Q B)) as Y.
 change (state aft q=word st (id (NpcDeepLdGate.incoming q))) in Y.
 rewrite (NpcDeepLdFlush.forward _ _ H _ Q) in Y. unfold NpcDeepLdFlush.value_in in Y.
 rewrite Rp,(proj2 (proj2 (NpcDeepLdFlush.alive_reset _ _ H _ Q))),D,andb_false_l,Al,Z,Ag in Y.
 destruct (NpcDeepLdFlush.killed st q) in Y;auto.
Qed.
Theorem next:state aft q=0 \/ state aft q=6 \/ state aft q=9 \/ state aft q=10.
Proof. destruct exact;auto. Qed.
End Run.
End PipelineSyncPl12.
