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

From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus LoadLogic.

From Huma Require Import HumaDutCsrNormalSlotGate HumaDutCsrNormalSlotMux
 HumaDutCsrNormalSlotHistory HumaDutStqFastGate HumaDutStqDataMerge.

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutStqDataTag HumaDutCsrPathRowIssue
 HumaDutCsrPathRowHistory.

From Huma Require Import HumaDutStqFastTypeQBWakeCsrCap HumaDutStqFastTypeQBWakeCsrDepart.
From Huma Require Import HumaDutStqFastTypeQBWakeCsrZero HumaDutStqFastTypeQBWakeCsrBinary
 HumaDutStqFastTypeQBWakeCsrInstant HumaDutPipelineHeldSleep HumaDutPipelineWakeClass
 HumaDutStqFastTypeQBWakeDemand HumaDutNpcDeepLdIqWakeRules HumaDutNpcDeepLdIqWakeEdge
 HumaDutNpcDeepLdIqWakeBus HumaDutStqFastTypeQBHeldQuietPool HumaDutFrontRetired
 HumaDutStqFastTypeQBWakeStart HumaDutStqDataArch HumaDutRobDoneEnqueue.
Module StqFastTypeQBWakeCsrSource.
Import CsrPathRowIssue CsrNormalSlotMux CsrNormalSlotHistory StqDataTag.
Definition operand (s:nat->IFF) t b m:=word (fst(s(S t))) (NpcDeepLdIqWakeRules.source b m).
Definition fresh st v:=forall r,0<r<32 -> v<>StqDataArch.tag_at st r.
Definition candidate (s:nat->IFF) t p b m :=
 let a:=fst(s(S t)) in let v:=operand s t b m in
 RobEnqueue.active a m /\ RobEnqueue.rank a m=0 /\
 NpcDeepLdIqWakeEdge.waiting b (fst(s p)) O=true /\
 StqFastTypeQBWakeDemand.asleep a v=true /\ 0<v<128 /\
 NpcDeepLdIqWakeBus.tag b (fst(s p)) O=v.
Lemma producer init env s t p :
 DutTrace.legal init env s (S p) -> StqFastTypeQPlain.no_atomic s (S p) ->
 load (fst(s(S p)))=true -> entry s t (S p) O O -> (S t<p)%nat ->
 StqFastTypeQBWakeCsrDepart.transition (fst(s p)) ->
 exists b m,candidate s t p b m /\
 let v:=operand s t b m in
 ((exists n,StqFastTypeQBWakeStart.owner s p v n) /\ fresh (fst(s p)) v \/ PipelineWakeClass.slow (fst(s p)) v).
Proof.
 intros L N G E T X.
 destruct (StqFastTypeQBWakeCsrBinary.remaining _ _ _ _ _ L G E T X) as (b&W&Y).
 destruct (PipelineHeldSleep.proved _ _ _ _ _ b L G E T W) as (m&A&B&U&V).
 rewrite V in Y.
 pose proof (prefix _ _ _ _ (S t) L ltac:(lia)) as Lt.
 destruct (Frame.at_edge _ _ _ _ Lt) as [d H].
 destruct (NpcDeepLdIqWakeRules.pins b m (proj1 A)) as (_&_&Address&_&_&Width&_).
 assert (D:0<operand s t b m<128).
 { pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ Width)) as K.
   rewrite Address in K. unfold operand. assert (J:word (fst(s(S t))) (NpcDeepLdIqWakeRules.source b m)<>0).
   { intro Z. rewrite Z in U. pose proof (StqFastTypeQBWakeCsrZero.clear _ _ _ _ Lt ltac:(intros a i F;apply N;lia)) as P. change (StqFastTypeQBWakeDemand.asleep (fst(s(S t))) 0=false) in P. congruence. }
   lia. }
 exists b,m. split;[exact (conj A (conj B (conj W (conj U (conj D V)))))|].
 pose proof (proj1 (StqFastTypeQBWakeCsrCap.before _ _ _ _ _ (S p) L E G ltac:(lia))) as Live.
 pose proof (proj1 (proj1 (CsrPathRowHistory.previous _ _ _ _ O L ltac:(lia) Live))) as Run.
 destruct (PipelineWakeClass.classify _ _ _ _ p _ L N ltac:(lia) Run D Y) as [[n O1]|Z];[|right;exact Z].
 left. split;[exists n;exact O1|]. intros r R.
 destruct O1 as [[Act Name] _]. cbv zeta. rewrite <-Name.
 exact (StqFastTypeQBHeldQuietPool.arch _ _ _ _ L N (FrontRetired.pending _ _ _ _ L N) p n r ltac:(lia) Run R Act).
Qed.
Definition safe s j:=forall t p,j=S p -> entry s t j O O -> (S t<p)%nat ->
 forall b m,candidate s t p b m ->
 let v:=operand s t b m in
 ((exists n,StqFastTypeQBWakeStart.owner s p v n) /\ fresh (fst(s p)) v \/ PipelineWakeClass.slow (fst(s p)) v) ->
 flag (fst(s p)) 52741=false /\
 ((S(S t)<=Nat.pred p)%nat -> flag (fst(s p)) 52756=true -> flag (fst(s(Nat.pred p))) 52741=false).
Lemma reduce init env s j :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 load (fst(s j))=true -> safe s j -> StqFastTypeQBWakeCsrInstant.safe s j.
Proof.
 intros L N G H t p D E T X. subst j.
 destruct (producer _ _ _ _ _ L N G E T X) as (b&m&B&Y).
 exact (H t p eq_refl E T b m B Y).
Qed.
Theorem priority init env s j v :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j -> (0<j)%nat ->
 StqDataMerge.hit (fst(s j)) v (StqFastGate.feed 24)=true ->
 safe s (last_load s j) ->
 (flag (fst(s j)) 52753 || flag (fst(s j)) 56672)=false.
Proof.
 intros L N B G X. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (CsrNormalSlotGate.live _ _ H (StqFastGate.grant24 _ _ _ H G)) as V.
 destruct (CsrNormalSlotHistory.past _ _ _ _ L ltac:(lia) V) as [T [Load _]].
 exact (StqFastTypeQBWakeCsrInstant.priority _ _ _ _ _ L N B G
    (reduce _ _ _ _ (prefix _ _ _ _ _ L (Nat.lt_le_incl _ _ T)) (fun a m A=>N a m ltac:(lia)) Load X)).
Qed.
End StqFastTypeQBWakeCsrSource.
