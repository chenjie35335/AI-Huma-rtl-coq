From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchTree HumaDutMatchExtract HumaDutMatchPipe HumaDutMatchRename HumaDutMatchDecode
  HumaDutMatchFtqLogic HumaDutLoadCore HumaDutMatchLatch HumaDutMatchDispatch HumaDutStqWrite.
Import MatchTree MatchExtract MatchPipe LoadLogic.
From Huma Require Import HumaDutMatchReplay HumaDutMatchPipeEdge HumaDutMatchDecodeBus HumaDutMatchPath
  HumaDutMatchHistory HumaDutMatchWrite HumaDutMatchRoutes HumaDutMatchMux HumaDutMatchRead
  HumaDutMatchSource HumaDutChecker HumaDutPriority HumaDutLoadDecode HumaDutMatchFtqRead.
Import MatchReplay MatchPipeEdge MatchDecodeBus.
From Huma Require Import HumaDutPipelineTimes HumaDutMatchRobPath HumaDutWbRobRetained.
From Huma Require Import HumaDutWbRobIngress HumaDutRobDoneAllocation HumaDutRobDoneBank HumaDutRobDoneEnqueue.
From Huma Require Import HumaDutGprOriginMatch HumaDutWbRobEdge HumaDutRobDoneHistory.
From Huma Require Import HumaDutWbRobGeneration HumaDutWbRobEnqueue HumaDutWbRobOrigin.
Module PipelineRetired.
Import MatchRobPath.
Lemma picked d st k r:observed d st -> MatchMux.chosen st (MatchPath.route k)=Some r ->
 RobEnqueue.active st (MatchRobPath.index r).
Proof.
 intros H E. rewrite (WbRobIngress.chosen _ _ _ H) in E.
 destruct (RobBank.choice st (k mod 8) 8) as [m|] eqn:C;[|discriminate].
 destruct (proj1 (RobAllocation.choice_hit _ _ H (k mod 8) 8 m ltac:(lia)) C) as [B Y].
 inversion E;subst.
 assert (I:MatchRobPath.index (WbRobIngress.lane m)=m).
 { do 8 (destruct m;[reflexivity|]);lia. }
 rewrite I. exact (conj B (proj1 (proj1 (RobAllocation.match_lane _ _ _) Y))).
Qed.
Lemma power init env s j : DutTrace.legal init env s j ->
 flag (at_cycle s j) PhysicalGuard.running=true -> powered (env j)=true.
Proof.
 intros L Y. destruct (MatchDecodeBus.reset _ _ _ _ L) as [d [H X]].
 pose proof (proj2 (Retire.reset_path _ _ _ H X)) as R.
 destruct (powered (env j));[reflexivity|].
 unfold at_cycle,flag,word in Y. rewrite R in Y. discriminate.
Qed.
Definition last_slot s j i t :=
 let n:=Z.to_nat (MatchRead.robid (at_cycle s j) i) in
 WbRobEdge.replaced (at_cycle s (S t)) n=true /\ WbRobRetained.unallocated s (S(S t)) j n.
Theorem chosen_source init env s j i a m : DutTrace.legal init env s j -> retired env s j i=Some (a,m) ->
 exists t,(S t<j)%nat /\ WbRobEnqueue.targets (at_cycle s (S t)) (Z.to_nat (MatchRead.robid (at_cycle s j) i)) m /\ rename_time env s (S t)=Some a /\
 (forall x,(S t<=x<j)%nat -> powered (env x)=true) /\ last_slot s j i t.
Proof.
 intro L. unfold retired,last_slot. set (k:=Z.to_nat _). destruct (nth_error MatchHistory.rows _) as [r|] eqn:Row;[|discriminate].
 clearbody k. induction j as [|h IH];[discriminate|]. destruct h as [|h];[discriminate|].
 cbn [rob] in IH |- *. destruct (flag (at_cycle s (S h)) PhysicalGuard.running) eqn:Run;[|discriminate].
 destruct (flag (at_cycle s (S h)) (id (MatchWrite.enable r))) eqn:WE.
 - unfold request. destruct (MatchMux.chosen _ _) as [p|] eqn:Y;[|discriminate].
   destruct (rename_time _ _ _) as [u|] eqn:T;[|discriminate].
   intro A. inversion A;subst. exists h. split;[lia|]. split.
   2: { split;[exact T|]. split.
     2: { split;[rewrite (GprOriginMatch.same _ _ _ Row);exact WE|intros z W;lia]. }
     intros x X. assert (x=S h) by lia. subst x.
        exact (power _ _ _ _ (DutEdge.previous _ _ _ _ L) Run). }
   destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
   assert (N:(k<128)%nat).
   { rewrite <-MatchReplay.sized. apply nth_error_Some. rewrite Row. discriminate. }
   assert (R:WbRobEdge.replaced (fst (s (S h))) k=true).
   { rewrite (GprOriginMatch.same _ _ _ Row). exact WE. }
   destruct (proj1 (WbRobEnqueue.allocation _ _ k p H N) (conj R Y)) as (b&B&->).
   assert (I:MatchRobPath.index (WbRobEnqueue.lane b)=b).
   { pose proof (proj1 (proj1 B)) as Q. clear - Q. do 8 (destruct b;[reflexivity|]);lia. }
   rewrite I. exact B.
 - intro X. destruct (IH (DutEdge.previous _ _ _ _ L) X) as (t&J&D&T&F&Y&Z).
   exists t. split;[lia|]. split;[exact D|]. split;[exact T|].
   split.
   2: { split;[exact Y|]. intros z W. destruct (Nat.eq_dec z (S h)) as [->|N];[|apply Z;lia].
        rewrite (GprOriginMatch.same _ _ _ Row). exact WE. }
   intros x B. destruct (Nat.eq_dec x (S h)) as [->|N];[|apply F;lia].
   exact (power _ _ _ _ (DutEdge.previous _ _ _ _ L) Run).
Qed.
Theorem held_source init env s j i a m : DutTrace.legal init env s j -> retired env s j i=Some (a,m) ->
 exists t,(S t<j)%nat /\ RobEnqueue.active (at_cycle s (S t)) m /\ rename_time env s (S t)=Some a /\
 (forall x,(S t<=x<j)%nat -> powered (env x)=true) /\ last_slot s j i t.
Proof.
 intros L R. destruct (chosen_source _ _ _ _ _ _ _ L R) as (t&T&[E _]&F).
 exists t. exact (conj T (conj E F)).
Qed.
Lemma generation init env s j i a m :
 DutTrace.legal init env s j -> retired env s j i=Some (a,m) ->
 let n:=Z.to_nat (MatchRead.robid (at_cycle s j) i) in
 RobHistory.sourced env s j n ->
 exists t,WbRobGeneration.origin env s j n t m /\ rename_time env s (S t)=Some a.
Proof.
 intros L R n (b&C&Y&_).
 destruct (chosen_source _ _ _ _ _ _ _ L R) as (t&T&D&X&P&E&H).
 fold n in D. change (WbRobEdge.replaced (at_cycle s (S t)) n=true) in E.
 change (WbRobRetained.unallocated s (S(S t)) j n) in H.
 assert (b=S t).
 { pose proof (proj1 C) as B.
   destruct (Nat.lt_trichotomy b (S t)) as [A|[A|A]];auto.
   - pose proof (proj2 (proj2 C) (S t) ltac:(lia)) as Q. unfold at_cycle in E. congruence.
   - specialize (H b ltac:(lia)). congruence. }
 subst b. exists t. exact (conj (conj C D) X).
Qed.
Lemma quiet env s j i t :
 last_slot s j i t ->
 RobHistory.sourced env s j (Z.to_nat (MatchRead.robid (at_cycle s j) i)) ->
 forall v,(S t<=v<j)%nat -> flag (at_cycle s v) 89879=false.
Proof.
 intros [E H] (b&(B0&F&U)&Y&_) v J.
 assert (b=S t).
 { destruct (Nat.lt_trichotomy b (S t)) as [A|[A|A]];auto.
   - specialize (U (S t) ltac:(lia)). unfold at_cycle in *. congruence.
   - specialize (H b ltac:(lia)). unfold at_cycle in *. congruence. }
 subst b. exact (proj1 (proj2 (F v J))).
Qed.
Theorem source init env s j i a m : DutTrace.legal init env s j -> retired env s j i=Some (a,m) ->
 exists t,(S t<j)%nat /\ RobEnqueue.active (at_cycle s (S t)) m /\ rename_time env s (S t)=Some a.
Proof.
 intros L R. destruct (held_source _ _ _ _ _ _ _ L R) as (t&J&D&T&_).
 exists t. exact (conj J (conj D T)).
Qed.
Theorem active init env s j i a m : DutTrace.legal init env s j ->
 retired env s j i=Some (a,m) ->
 (0<a)%nat /\ take_decode (at_cycle s a)=true /\
 exists b t,(a<b<=t /\ S t<j)%nat /\ take_rename (at_cycle s b)=true /\
 (forall v,(a<=v<=t)%nat -> powered (env v)=true) /\
 (forall v,(a<v<b)%nat -> take_decode (at_cycle s v)=false) /\
 (forall v,(b<v<=t)%nat -> take_rename (at_cycle s v)=false).
Proof.
 intros L R. destruct (source _ _ _ _ _ _ _ L R) as (t&T&V&A).
 destruct (PipelineTimes.dispatch _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ t L ltac:(lia)) A)
   as ((P&J)&D&U&b&B&K&F&G).
 split;[exact P|]. split;[exact D|]. exists b,t.
 exact (conj (conj B T) (conj K (conj U (conj F G)))).
Qed.
End PipelineRetired.
