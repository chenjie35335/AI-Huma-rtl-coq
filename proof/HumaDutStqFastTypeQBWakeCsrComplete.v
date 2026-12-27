From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutGuard.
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
From Huma Require Import HumaDutLoadCore.
Import Bus LoadLogic.

From Huma Require Import HumaDutArb.
Import Arb.

From Huma Require Import HumaDutArbIssue HumaDutArbProducer.

From Huma Require Import HumaDutCsrNormalSlotGate HumaDutCsrNormalSlotMux
 HumaDutCsrNormalSlotHistory HumaDutMatchDecodeBus HumaDutStqFastGate HumaDutStqDataMerge.

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutStqDataTag HumaDutNpcDeepLifeWait
 HumaDutCsrPathRowHistory.

From Huma Require Import HumaDutStqFastTypeQBWakeCsrSource HumaDutEdge.

From Huma Require Import HumaDutStqFastTypeQBWakeCsrHead HumaDutStqFastTypeQBWakeCsrCap
 HumaDutStqFastTypeQBWakeMux HumaDutStqFastTypeQBWakeBroadcast HumaDutPipelineWakeDivOwner 
 HumaDutCsrPathIqAfterDisjoint HumaDutArbResults.
Module StqFastTypeQBWakeCsrComplete.
Import CsrNormalSlotMux CsrNormalSlotHistory StqDataTag StqFastTypeQBWakeCsrSource.
Lemma recent init env s k i v :
 DutTrace.legal init env s (S(S k)) -> StqFastTypeQPlain.no_atomic s (S(S k)) ->
 MatchDecodeBus.powered (env (S(S k)))=true -> MatchDecodeBus.powered (env (S k))=true ->
 flag (fst(s(S(S k)))) PhysicalGuard.running=true ->
 (i<4)%nat -> v<>0 ->
 pick (fst(s(S(S k)))) 7 (StqFastTypeQBWakeBroadcast.tag (StqFastTypeQBWakeBroadcast.lane i))=v ->
 fresh (fst(s(S(S k)))) v.
Proof.
 intros L N R P U I NZ E r B T. subst v.
 pose proof (DutEdge.previous _ _ _ _ L) as Prev.
 destruct (Frame.at_edge _ _ _ _ L) as [d H]. destruct (Frame.at_edge _ _ _ _ Prev) as [f J].
 rewrite T in NZ.
 pose proof (CsrPathIqAfterDisjoint.protected _ _ _ _ r L
   (NpcDeepLifeWait.power _ _ _ _ L R) (NpcDeepLifeWait.power _ _ _ _ Prev P) (or_introl N) B NZ) as X.
 pose proof (proj2 (ArbProducer.silent _ _) (proj2 (ArbResults.quiet _ _ _ J) X)) as Y.
 pose proof (ArbIssue.on_trace _ _ _ _ _ L NZ) as D.
 unfold Arb.write in D. cbv zeta in D. rewrite U,Y,(StqFastTypeQBWakeMux.written _ _ H _ _ I NZ T) in D.
 discriminate.
Qed.
Lemma clear init env s j :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 load (fst(s j))=true -> StqFastTypeQBWakeCsrHead.safe s j.
Proof.
 intros L N G t p D E T b m C v (i&I&F&Y). subst j. exfalso.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 assert (M:StqFastTypeQPlain.no_atomic s p) by (intros a l A;apply N;lia).
 assert (NZ:v<>0) by (unfold v;destruct C as (_&_&_&_&B&_);lia).
 destruct (CsrPathRowHistory.previous _ _ _ _ O L ltac:(lia) (proj1 (StqFastTypeQBWakeCsrCap.before _ _ _ _ _ (S p) L E G ltac:(lia)))) as [[R [_ U]] _].
 destruct I as [I|I].
 - apply (StqFastTypeQBWakeCsrHead.mapped _ _ _ _ _ _ _ L N G E T C).
   pose proof (proj1 (StqFastTypeQBWakeCsrCap.before _ _ _ _ _ p L E G ltac:(lia))) as A.
   destruct p as [|[|k]];try lia.
   destruct (CsrPathRowHistory.previous _ _ _ _ O P ltac:(lia) A) as [[V _] _].
   exact (recent _ _ _ _ i v P M R V U I NZ Y).
 - destruct (PipelineWakeDivOwner.owner _ _ _ _ i v P M ltac:(lia) I R NZ F Y) as [n W].
   exact (StqFastTypeQBWakeCsrHead.no_owner _ _ _ _ _ _ _ n L N G E T C W).
Qed.
Theorem priority init env s j v :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j -> (0<j)%nat ->
 StqDataMerge.hit (fst(s j)) v (StqFastGate.feed 24)=true ->
 (flag (fst(s j)) 52753 || flag (fst(s j)) 56672)=false.
Proof.
 intros L N B G. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (CsrNormalSlotGate.live _ _ H (StqFastGate.grant24 _ _ _ H G)) as V.
 destruct (CsrNormalSlotHistory.past _ _ _ _ L ltac:(lia) V) as [T [Load _]].
 exact (StqFastTypeQBWakeCsrHead.priority _ _ _ _ _ L N B G
    (clear _ _ _ _ (prefix _ _ _ _ _ L (Nat.lt_le_incl _ _ T)) (fun a m A=>N a m ltac:(lia)) Load)).
Qed.
End StqFastTypeQBWakeCsrComplete.
