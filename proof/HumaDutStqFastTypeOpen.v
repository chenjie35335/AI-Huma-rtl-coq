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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
From Huma Require Import HumaDutStqHistory HumaDutStoreBus HumaDutStoreDecode
 HumaDutStoreDecodeData HumaDutLoadAddress.
From Huma Require Import HumaDutStqCommit HumaDutStqGates0 HumaDutStqGates1
  HumaDutStqEffects HumaDutLoadHistory HumaDutLoadFetch HumaDutLoadDecode
  HumaDutNpc HumaDutNpcRob HumaDutEdgeRetire.
Import StqTrace StqCommit StqHistory StqWrite.
From Huma Require Import HumaDutStqProtocol HumaDutReadRoute.
Import StqProtocol LoadLogic.
From Huma Require Import HumaDutSqWbd HumaDutSqCursor.
Import SqWbd SqCursor.
From Huma Require Import HumaDutSqGates.
Import SqGates.
From Huma Require Import HumaDutSqPrefix HumaDutCsrIrq HumaDutLdEnable HumaDutRobFlags.
From Huma Require Import HumaDutSqFlush HumaDutUpstream.
From Huma Require Import HumaDutRetire HumaDutSqNormal HumaDutSqNextControl HumaDutSqNextWb.
Import SqNextControl SqNextWb.
From Huma Require Import HumaDutSqNextPermit HumaDutStqFastTypeScPath HumaDutMemReadyPermit.
Module StqFastTypeOpen.
Import SqNextControl SqNextPermit MemReadyPermit.
Definition lifetime (s:nat->IFF) j q :=
 exists a, (a<j)%nat /\ fresh (fst (s a)) q=true /\
   forall t, (a<t<j)%nat -> live (fst (s t)) q=true.
Definition failure st q := resolve st q && negb (succeeds st q).
Theorem retained s j q : lifetime s j q -> ~ fired commit s j q ->
 (suppressed (controls s j q)=false <->
  forall t,(t<j)%nat -> failure (fst (s t)) q=true ->
   (forall k,(t<=k<j)%nat -> live (fst (s k)) q=true) ->
   exists r, (t<r<j)%nat /\ resolve (fst (s r)) q=true /\ succeeds (fst (s r)) q=true).
Proof.
 induction j as [|j IH];intros [a [A [F U]]] C;[lia|].
 cbn [controls]. unfold next.
 destruct (Nat.eq_dec a j) as [->|N].
 - rewrite F. split;[|reflexivity]. intros _ t T _ V. specialize (V j ltac:(lia)).
   unfold live in V. rewrite F,andb_false_r in V. discriminate.
 - pose proof (U j ltac:(lia)) as W.
   pose proof (proj1 (negb_true_iff _) (proj2 (proj1 (andb_true_iff _ _) W))) as Z.
   assert (Y:commit (fst (s j)) q=false).
   { destruct (commit _ _) eqn:E;[|reflexivity]. exfalso. apply C. exists j.
     split;[lia|]. split;[exact E|]. intros k K;apply U;lia. }
   assert (P:~fired commit s j q).
   { intros [t [T [B V]]]. apply C. exists t. split;[lia|]. split;[exact B|].
     intros k K. destruct (Nat.eq_dec k j) as [->|D];[exact W|apply V;lia]. }
   assert (D0:lifetime s j q) by (exists a;split;[lia|];split;[exact F|intros k K;apply U;lia]). specialize (IH D0 P).
   rewrite Z. cbn [step suppressed]. unfold block_commit,failure in *. rewrite Y,andb_false_l,orb_false_r.
   split.
   + intros H t T B V. destruct (resolve (fst (s j)) q) eqn:R.
     * apply negb_false_iff in H. destruct (Nat.eq_dec t j) as [->|D].
       -- rewrite R,H in B. discriminate.
       -- exists j. split;[lia|auto].
     * destruct (Nat.eq_dec t j) as [->|D];[rewrite R in B;discriminate|].
       destruct (proj1 IH H t ltac:(lia) B (fun k K=>V k ltac:(lia))) as [r [M G]].
       exists r. split;[lia|exact G].
   + intro H. destruct (resolve (fst (s j)) q) eqn:R.
     * destruct (succeeds (fst (s j)) q) eqn:S0;[reflexivity|].
       destruct (H j ltac:(lia) ltac:(rewrite R,S0;reflexivity) (fun k K=>U k ltac:(lia))) as [r [M _]]. lia.
     * apply IH. intros t T B V.
       assert (G:forall k,(t<=k<S j)%nat -> live (fst (s k)) q=true).
       { intros k K. destruct (Nat.eq_dec k j) as [->|D];[exact W|apply V;lia]. }
       destruct (H t ltac:(lia) B G) as [r [M [D E]]].
       destruct (Nat.eq_dec r j) as [->|N0];[congruence|]. exists r. split;[lia|auto].
Qed.
Definition ordinary env s j q := lifetime s j q /\ ~ fired commit s j q /\
 StqFastTypeScPath.ordinary env s j q.
Theorem reduction start env s j i :
 DutTrace.legal start env s j -> (i<8)%nat ->
 let q:=qid (fst (s j)) i in ordinary env s j q ->
 (contract s j i <-> owned s j i /\
   forall t,(t<j)%nat -> failure (fst (s t)) q=true ->
   (forall k,(t<=k<j)%nat -> live (fst (s k)) q=true) ->
   exists r, (t<r<j)%nat /\ resolve (fst (s r)) q=true /\ succeeds (fst (s r)) q=true).
Proof.
 intros L I q (A & B & D). pose proof (StqFastTypeScPath.plain_history _ _ _ _ q L (proj1 (StqTrace.on_trace _ _ _ _ _ L I)) D) as V.
 split.
 - intros [W [R _]]. exact (conj W (proj1 (retained s j q A B) R)).
 - intros [W R]. exact (conj W (conj (proj2 (retained s j q A B) R) (or_introl V))).
Qed.
Theorem permit start env s j i :
 DutTrace.legal start env s j -> (i<8)%nat ->
 let q:=qid (fst (s j)) i in ordinary env s j q ->
 owned s j i -> ~ fired resolve s j q -> contract s j i.
Proof.
 intros L I q O W N. apply (proj2 (reduction _ _ _ _ _ L I O)). split;[exact W|].
 intros t T B V. exfalso. apply N. exists t. exact (conj T (conj (proj1 (proj1 (andb_true_iff _ _) B)) V)).
Qed.
End StqFastTypeOpen.
