From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneRecovery HumaDutRobDoneCapacity HumaDutRobDoneOccupancy
 HumaDutRobDoneSpan HumaDutRobDoneStep HumaDutRobDoneCursor HumaDutRobDoneProgress
 HumaDutRobDoneRetention HumaDutRobDoneAllocation HumaDutRobDoneEnqueue
 HumaDutWbRobEdge HumaDutRetire.
From Huma Require Import HumaDutRobDoneOrigin HumaDutRobDoneRoom HumaDutWbRobRetained HumaDutMatchDecodeBus HumaDutMatchPipeEdge.
Module NpcDeepLifeWindow.
Import RobRecover RobOccupancy WbRobRetained.
Definition running env (s:nat->IFF) q :=
 MatchDecodeBus.powered (env q)=true /\ flag (fst(s q)) 89879=false.
Definition holds st n :=
 forall x, 0<=x<Done.count st -> RobProgress.address st x=Z.of_nat n ->
  if flag st 57664 then x<=offset st else used st<=x.
Lemma next init env s q : DutTrace.legal init env s (S q) ->
 running env s q ->
 let st:=fst(s q) in let after:=fst(s(S q)) in
 RobCapacity.valid st /\ RobCapacity.bounded st /\
 RobCursor.head after=RobHeadStep.moved st /\
 Done.count after=(if flag st 57664 then offset st+1 else Done.count st-used st+incoming st).
Proof.
 intros L [R F] st after. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 destruct (RobCapacity.reset_value _ _ _ _ P) as [b B].
 destruct b;[|unfold MatchDecodeBus.powered,flag,word in R;pose proof (proj2 B) as B0;change (sfind 2 (env q)=value 1 0) in B0;rewrite B0 in R;discriminate R].
 destruct q as [|q].
 - rewrite (MatchPipeEdge.begin_reset _ _ _ _ L) in R. discriminate R.
 - destruct (RobCapacity.on_trace _ _ _ _ P) as [V A].
   pose proof (proj1 (RobHeadStep.on_trace _ _ _ _ true L B)) as M.
   pose proof (RobOccupancy.on_trace _ _ _ _ true L B) as C.
   rewrite (proj1 (RobCapacity.step _ _ H V)) in C. unfold RobCapacity.next_count in C.
   unfold RobHeadStep.update in M. rewrite F in C,M. rewrite (kept _ _ H) in C.
   exact (conj V (conj A (conj M C))).
Qed.
Lemma occupied init env s q n :
 DutTrace.legal init env s (S q) -> (0<q)%nat ->
 live (fst(s q)) n -> (n<128)%nat -> WbRobEdge.replaced (fst(s q)) n=false.
Proof.
 intros L Q [x [X A]] N. destruct q;[lia|].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 destruct (RobCapacity.on_trace _ _ _ _ P) as [V B].
 rewrite (RobRetention.replaced _ _ N). exact (RobAllocation.occupied _ _ H n x V B N X A).
Qed.
Lemma inserted init env s q n :
 DutTrace.legal init env s (S q) -> running env s q -> (n<128)%nat ->
 WbRobEdge.replaced (fst(s q)) n=true -> live (fst(s(S q))) n.
Proof.
 intros L R N A. destruct (next _ _ _ _ L R) as (V & B & M & C).
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (proj1 (RobRetention.interval _ _ _ H N) A) as (r & I & D).
 unfold RobCapacity.bounded in B.
 destruct (flag (fst(s q)) 57664) eqn:Y;[pose proof (RobRoom.recovered _ _ H Y);lia|].
 exists (Done.count (fst(s q))+r-used (fst(s q))). split;[lia|].
 rewrite (RobOrigin.move _ _ _ M). unfold RobEnqueue.target in D.
 replace (used (fst(s q)) + (Done.count (fst(s q))+r-used (fst(s q))))
   with (Done.count (fst(s q))+r) by lia. exact D.
Qed.
Lemma advance init env s q n :
 DutTrace.legal init env s (S q) -> running env s q ->
 live (fst(s q)) n -> holds (fst(s q)) n -> live (fst(s(S q))) n.
Proof.
 intros L R (x & X & E) A. specialize (A x X E).
 destruct (next _ _ _ _ L R) as (V & B & M & C).
 unfold RobCapacity.bounded in B.
 exists (x-used (fst(s q))). split.
 - destruct (flag (fst(s q)) 57664) eqn:Y;[|lia].
   destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
   pose proof (suspended _ _ H Y). lia.
 - rewrite (RobOrigin.move _ _ _ M). replace (used (fst(s q))+(x-used (fst(s q)))) with x by lia. exact E.
Qed.
Theorem segment init env s t k n :
 DutTrace.legal init env s (S k) -> (t<k)%nat -> (n<128)%nat ->
 WbRobEdge.replaced (fst(s t)) n=true ->
 (forall q,(t<=q<k)%nat -> running env s q) ->
 (forall q,(t<q<k)%nat -> holds (fst(s q)) n) ->
 live (fst(s k)) n /\ unallocated s (S t) (S k) n.
Proof.
 induction k as [|k IH];intros L T N A R V;[lia|].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 assert (D:live (fst(s(S k))) n /\ unallocated s (S t) (S k) n).
 { destruct (Nat.eq_dec t k) as [->|E].
   - split;[exact (inserted _ _ _ _ _ P (R k ltac:(lia)) N A)|intros q Q;lia].
   - destruct (IH P ltac:(lia) N A ltac:(intros;apply R;lia) ltac:(intros;apply V;lia)) as [Y Z].
     split;[exact (advance _ _ _ _ n P (R k ltac:(lia)) Y (V k ltac:(lia)))|exact Z]. }
 split;[exact (proj1 D)|]. intros q Q. destruct (Nat.eq_dec q (S k)) as [->|E].
 - exact (occupied _ _ _ _ _ L ltac:(lia) (proj1 D) N).
 - apply (proj2 D);lia.
Qed.
End NpcDeepLifeWindow.
