From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutStore.
Import NativeStore.
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutLoadCore.

Import LoadLogic.

From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPort
 HumaDutWbRobRetained.
From Huma Require Import HumaDutNpcDeepLaunch.
From Huma Require Import HumaDutNpcDeepRelay.

From Huma Require Import HumaDutNpcDeepProtect.

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutNpcDeepPickAssignment.
From Huma Require Import HumaDutWbRobEnqueue HumaDutMatchPipeEdge.
From Huma Require Import HumaDutNpcDeepLifeWindow.
From Huma Require Import HumaDutNpcDeepLifeCarry HumaDutNpcDeepLifeGiven.
From Huma Require Import HumaDutNpcDeepLifeWait HumaDutNpcNextPort.
From Huma Require Import HumaDutNpcDeepEpochUnique.
Module NpcDeepEpochEarlier.
Import WbRobRetained NpcDeepEpochUnique NpcNextPort.
Definition seen (s:nat->IFF) n k l := hit (fst(s(S k))) l (Z.of_nat n)=true.
Lemma launch init env s n k l :
 DutTrace.legal init env s (S k) -> seen s n k l ->
 (0<k)%nat /\ MatchDecodeBus.powered (env k)=true /\
 flag (fst(s k)) (RobExecute.issued l)=true /\
 RobIssueData.source (fst(s k)) l=Z.of_nat n.
Proof.
 intros L I. destruct (proj1 (andb_true_iff _ _) I) as [I0 Tag].
 destruct (NpcDeepLaunch.recent _ _ _ _ _ L I0) as [[_ R] A].
 assert (P:MatchDecodeBus.powered (env k)=true).
 { change (sfind 2 (env k)=value 1 1) in R.
   unfold MatchDecodeBus.powered,flag,word. rewrite R. reflexivity. }
 split.
 - destruct k;[|lia]. rewrite (MatchPipeEdge.begin_reset _ _ _ _ L) in P. discriminate.
 - split;[exact P|]. split;[exact A|].
   destruct (NpcDeepRelay.issue _ _ _ _ _ L I0) as [_ (_ & _ & _ & _ & _ & _ & _ & _ & X)].
   exact (eq_trans (eq_sym X) (proj1 (Z.eqb_eq _ _) Tag)).
Qed.
Definition history s n t k := forall p b,(t<=p<k)%nat -> seen s n p b -> owned s n p b.
Definition guarded (s:nat->IFF) t k n :=
 forall q,(t<q<k)%nat -> unallocated s (S t) q n ->
 NpcDeepLifeWait.survives (fst(s q)) n /\
 ((S q<k)%nat -> NpcDeepProtect.store_silent (fst(s q)) n).
Theorem segment init env s t k n m l :
 DutTrace.legal init env s (S k) -> (S t<k)%nat -> (n<128)%nat ->
 WbRobEnqueue.targets (fst(s(S t))) n m -> NpcDeepLifeGiven.branch (fst(s(S t))) m ->
 NpcDeepPickAssignment.path s t m k l ->
 (forall q,(S t<=q<k)%nat -> NpcDeepLifeWindow.running env s q) ->
 MatchDecodeBus.powered (env k)=true ->
 history s n (S t) k -> guarded s (S t) k n ->
 unallocated s (S(S t)) (S k) n.
Proof.
 intros L T N V E D R K H A q Q.
 induction q as [q IH] using lt_wf_ind.
 pose proof (prefix _ _ _ _ (S q) L ltac:(lia)) as P.
 assert (C:MatchDecodeBus.powered (env q)=true).
 { destruct (Nat.eq_dec q k) as [->|B];[exact K|exact (proj1 (R q ltac:(lia)))]. }
 assert (Y:NpcDeepLifeCarry.orderly s (S t) q n).
 { intros p B. assert (U:unallocated s (S(S t)) p n).
   { intros r W. apply IH;lia. }
   destruct (A p ltac:(lia) U) as [G J].
   split;[exact G|]. intros F. split;[|apply J;lia].
   destruct p as [|p];[lia|].
   assert (M:forall b, hit (fst(s(S p))) b (Z.of_nat n)=false).
   { intros b. destruct (hit (fst(s(S p))) b (Z.of_nat n)) eqn:X;[exfalso|reflexivity].
     pose proof (H p b ltac:(lia) X) as W.
     destruct (launch _ _ _ n p b (prefix _ _ _ _ (S p) L ltac:(lia)) X) as (_&_&Z&_).
     exact (exclude init env s n t m k l p b (DutEdge.previous _ _ _ _ L) N ltac:(lia) V E D U Z W). }
   exact (conj (M true) (M false)). }
 exact (NpcDeepLifeCarry.segment init env s (S t) q n m P ltac:(lia) N V E
    ltac:(intros;apply R;lia) C Y q ltac:(lia)).
Qed.
End NpcDeepEpochEarlier.
