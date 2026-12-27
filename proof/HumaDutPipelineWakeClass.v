From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutLoadCore.

From Huma Require Import HumaDutStqFastTypeQBWakeStart HumaDutStqFastTypeQBWakeBroadcast
 HumaDutReadZero HumaDutBus.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutPipelineJoint.
From Huma Require Import HumaDutMatchDecodeBus HumaDutStqFastTypeQPlain HumaDutFrame.

From Huma Require Import HumaDutPipelineWakeOwner HumaDutPipelineWakeMul HumaDutStqFastTypeQBWakeVector
 HumaDutStqFastTypeQBWakeBus HumaDutNpcDeepLifeWait.
Module PipelineWakeClass.
Import MatchDecodeBus WbRobRetained Bus LoadLogic ReadZero StqFastTypeQBWakeBroadcast.
Definition slow st v := exists i,(i<4 \/ i=6 \/ i=7)%nat /\ flag st (id (live (lane i)))=true /\ pick st 7 (tag (lane i))=v.
Theorem classify init env s j k v :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 (0<k<j)%nat -> powered (env k)=true -> 0<v<128 ->
 StqFastTypeQBWakeBus.awakened (fst(s k)) v=true ->
 (exists n,StqFastTypeQBWakeStart.owner s k v n) \/ slow (fst(s k)) v.
Proof.
 intros L N K R V X.
 pose proof (prefix _ _ _ _ k L ltac:(lia)) as P. destruct (Frame.at_edge _ _ _ _ P) as [d H].
 destruct (StqFastTypeQBWakeVector.source _ _ _ H V X) as (i&I&F&E).
 destruct (le_dec 14 i).
 { left. exact (PipelineWakeOwner.lsu _ _ _ _ _ i v L N K ltac:(lia) (NpcDeepLifeWait.power _ _ _ _ P R) ltac:(lia) F E). }
 destruct (le_dec 8 i).
 { left. exact (PipelineWakeOwner.alu _ _ _ _ _ i v L N K ltac:(lia) R ltac:(lia) F E). }
 destruct (Nat.eq_dec i 4) as [->|A].
 { left. rewrite <-E. rewrite <-E in V. exact (PipelineWakeMul.owner _ _ _ _ false P
     (PipelineJoint.plain s j k N ltac:(lia)) (proj1 K) R F ltac:(change (pick (fst(s k)) 7 (tag (lane 4))<>0);lia)). }
 destruct (Nat.eq_dec i 5) as [->|B].
 { left. rewrite <-E. rewrite <-E in V. exact (PipelineWakeMul.owner _ _ _ _ true P
     (PipelineJoint.plain s j k N ltac:(lia)) (proj1 K) R F ltac:(change (pick (fst(s k)) 7 (tag (lane 5))<>0);lia)). }
 right. exists i;split;[lia|auto].
Qed.
End PipelineWakeClass.
