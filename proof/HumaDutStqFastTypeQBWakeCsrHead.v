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
From Huma Require Import HumaDutEdge.
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutCsrNormalIssue HumaDutCsrNormalSlotGate HumaDutCsrNormalSlotMux
 HumaDutCsrNormalSlotHistory HumaDutMatchDecodeBus HumaDutStqFastGate HumaDutStqDataMerge.

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutStqDataTag HumaDutCsrPathRowIssue
 HumaDutNpcDeepLifeWait HumaDutCsrPathSerialFirst HumaDutCsrPathSerialType.

From Huma Require Import HumaDutGprIqOneHot.
From Huma Require Import HumaDutCsrPathSerialOwner HumaDutRobDoneEnqueue HumaDutRobDonePhysical
 HumaDutRobDonePort HumaDutWbRobNonzero HumaDutStqFastTypeQBWakeCsrSource
 HumaDutStqFastTypeQBWakeCsrRead HumaDutCsrPathIqDependency HumaDutCsrPathIqOrdered
 HumaDutCsrPathIqVersion HumaDutCsrPathIqVersionWriter HumaDutStqFastTypeQBWakeStart
 HumaDutStqFastTypeQBHeldQuietPool HumaDutFrontRetired HumaDutEdge HumaDutPipelineWakeClass.
Module StqFastTypeQBWakeCsrHead.
Import CsrPathRowIssue CsrNormalSlotMux CsrNormalSlotHistory StqDataTag StqFastTypeQBWakeCsrSource.
Lemma unique st m u : RobEnqueue.active st m -> RobEnqueue.active st u ->
 RobEnqueue.rank st m=0 -> RobEnqueue.rank st u=0 -> m=u.
Proof.
 intros [_ M] [_ U] B C. unfold RobEnqueue.rank in B,C.
 destruct (Nat.lt_trichotomy m u) as [E|[E|E]];[pose proof (RobEnqueue.ordered _ _ _ E M)| |pose proof (RobEnqueue.ordered _ _ _ E U)];lia.
Qed.
Lemma active init env s t p m : DutTrace.legal init env s (S p) ->
 load (fst(s(S p)))=true -> entry s t (S p) O O -> (S t<p)%nat ->
 RobEnqueue.active (fst(s(S t))) m -> RobEnqueue.rank (fst(s(S t))) m=0 ->
 MatchDecodeBus.powered (env p)=true /\ CsrPathIqOrdered.frontier s p O /\
 WbRobNonzero.allocated_lane s p (RobPhysical.index (fst(s p)) O) t m.
Proof.
 intros L Load [[T [I U]] [F A]] T0 Act Rank.
 destruct (Frame.at_edge _ _ _ _ L) as [d D].
 pose proof (eq_trans (eq_sym (CsrNormalIssue.accepted _ _ D)) Load) as E.
 destruct (CsrPathRowIssue.issued _ _ _ _ O L ltac:(lia) ltac:(lia)
    (proj1 (proj1 (andb_true_iff _ _) E))) as (b&l&[h [[[B [W V]] [R X]] P]]&G&Y&_&Run).
 pose proof (proj2 (GprIqOneHot.selected _ _ O O D ltac:(lia) I A) h W) as Z.
 rewrite X in Z. destruct (Nat.eqb_spec O h) as [<-|];[|discriminate].
 assert (Q:b=t).
 { destruct (Nat.lt_trichotomy b t) as [K|[K|K]];[|exact K|].
   - rewrite (V (S t) ltac:(lia)) in F. discriminate.
   - rewrite (U (S b) ltac:(lia)) in R. discriminate. }
 subst b.
 destruct (CsrPathSerialType.sent _ _ _ t l (S p) L ltac:(lia) (proj1 Y)
    (fun q V0=>proj2 (proj2 (Run q V0))) G Load) as [Op K].
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [f J].

 pose proof (unique _ _ _ Act Y Rank (proj2 (CsrPathSerialFirst.first _ _ J _ Y Op))) as M. subst l.
 destruct (CsrPathSerialOwner.inserted _ _ _ t m (prefix _ _ _ _ _ L T) (Run (S t) ltac:(lia)) Y Op K)
   as (n&N&C&B0&W0).
 pose proof (proj1 (Run p ltac:(lia))) as R0.
 destruct (CsrPathSerialOwner.stable _ _ _ t p n (DutEdge.previous _ _ _ _ L) ltac:(lia) N C
    ltac:(intros;apply Run;lia) R0) as [Hd Z0].
 destruct Hd as [Z0' [Live _]].
 assert (V0:RobPhysical.index (fst(s p)) O=n).
 { unfold RobPhysical.index,RobPort.address. rewrite Z0',Z.add_0_r,Z.mod_small,Nat2Z.id by lia. reflexivity. }
 split;[exact R0|]. split;[split;[lia|right;auto]|]. rewrite V0.
 split;[|exact W0]. split;[lia|exact (conj B0 Z0)].
Qed.
Lemma mapped init env s t p b m :
 DutTrace.legal init env s (S p) -> StqFastTypeQPlain.no_atomic s (S p) ->
 load (fst(s(S p)))=true -> entry s t (S p) O O -> (S t<p)%nat ->
 candidate s t p b m -> ~fresh (fst(s p)) (operand s t b m).
Proof.
 intros L N G E T (A&B&_&_&D&_) X.
 destruct (active _ _ _ _ _ _ L G E T A B) as [Pow [Head Lane]].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (StqFastTypeQBWakeCsrRead.source _ _ _ _ _ b (prefix _ _ _ _ (S t) L ltac:(lia)) A
    ltac:(unfold operand in D;cbv zeta;lia)) as (d&u&r&Sample&R&Tag).
 assert (W:CsrPathIqVersionWriter.writer env s p O u m) by (exists t,d;auto).
 assert (M:StqFastTypeQPlain.no_atomic s p) by (intros a i J;apply N;lia).
 pose proof (CsrPathIqDependency.automatic_front _ _ _ _ _ _ _ _ P M (FrontRetired.pending _ _ _ _ P M)
   Head W ltac:(lia) R) as Link.
 pose proof (proj1 Sample).
 apply (X r R). unfold operand. rewrite Tag.
 exact (CsrPathIqVersion.sound _ _ _ _ O r u m P (NpcDeepLifeWait.power _ _ _ _ P Pow)
     ltac:(lia) R ltac:(lia) Link).
Qed.
Lemma no_owner init env s t p b m n :
 DutTrace.legal init env s (S p) -> StqFastTypeQPlain.no_atomic s (S p) ->
 load (fst(s(S p)))=true -> entry s t (S p) O O -> (S t<p)%nat ->
 candidate s t p b m -> ~StqFastTypeQBWakeStart.owner s p (operand s t b m) n.
Proof.
 intros L N G E T C [[A W] _].
 pose proof (proj1 (active _ _ _ _ _ _ L G E T (proj1 C) (proj1 (proj2 C)))) as R.
 apply (mapped _ _ _ _ _ _ _ L N G E T C). intros r B. rewrite <-W.
 exact (StqFastTypeQBHeldQuietPool.arch _ _ _ _ L N (FrontRetired.pending _ _ _ _ L N) p n r ltac:(lia) R B A).
Qed.
Definition safe s j:=forall t p,j=S p -> entry s t j O O -> (S t<p)%nat ->
 forall b m,candidate s t p b m ->
 let v:=operand s t b m in
 PipelineWakeClass.slow (fst(s p)) v ->
 flag (fst(s p)) 52741=false /\
 ((S(S t)<=Nat.pred p)%nat -> flag (fst(s p)) 52756=true -> flag (fst(s(Nat.pred p))) 52741=false).
Lemma reduce init env s j :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 load (fst(s j))=true -> safe s j -> StqFastTypeQBWakeCsrSource.safe s j.
Proof.
 intros L N G H t p D E T b m C v [[_ X]|Y];subst j.
 - exfalso. exact (mapped _ _ _ _ _ _ _ L N G E T C X).
 - exact (H t p eq_refl E T b m C Y).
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
 exact (StqFastTypeQBWakeCsrSource.priority _ _ _ _ _ L N B G
    (reduce _ _ _ _ (prefix _ _ _ _ _ L (Nat.lt_le_incl _ _ T)) (fun a m A=>N a m ltac:(lia)) Load X)).
Qed.
End StqFastTypeQBWakeCsrHead.
