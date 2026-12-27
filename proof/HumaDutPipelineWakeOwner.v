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

From Huma Require Import HumaDutStqFastTypeQBHeldWaiting.
Import StqFastTypeQBHeldWaiting.

From Huma Require Import HumaDutRobDoneIndex.

From Huma Require Import HumaDutLoadCore.

From Huma Require Import HumaDutStqFastTypeQBWakeStart HumaDutStqFastTypeQBWakeBroadcast
 HumaDutReadZero HumaDutBus.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutStqFastTypeQBWakePending HumaDutPipelineJoint.
From Huma Require Import HumaDutMatchDecodeBus HumaDutCsrPathRowIssue HumaDutCsrPathRowLaunch
 HumaDutStqFastTypeQBHeldDest HumaDutNpcDeepLdIqReturn HumaDutGprIqLayout HumaDutStqFastTypeQPlain
 HumaDutPipelineCoverage HumaDutStqFastTypeQBWakeEmit HumaDutFrame HumaDutStateNextLocal.
From Huma Require Import HumaDutExLoadReplay HumaDutExLoadFinal HumaDutExLoadPackets
 HumaDutExLoadResponse HumaDutStateNextProducer HumaDutCsrPathIqLoadMatch
 HumaDutCsrPathIqLoadResult HumaDutNpcDeepLdIqLsuPins HumaDutNpcDeepLdIqLsuWake.
Module PipelineWakeOwner.
Import MatchDecodeBus WbRobRetained Bus LoadLogic CsrPathRowIssue CsrPathRowLaunch ReadZero.
Theorem issued init env s j k u :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 (0<k<j)%nat -> (u<6)%nat -> powered (env k)=true -> flag (fst(s k)) (emit u)=true ->
 let n:=Z.to_nat (tag (fst(s k)) u) in
 StateNextLocal.active (fst(s k)) n /\
 Z.testbit (RobIndex.phy_pending (fst(s k)) n) 0=true /\
 recorded_tag (fst(s k)) n=StqFastTypeQBHeldDest.dest (fst(s k)) u.
Proof.
 intros L N K U R E n.
 pose proof (prefix _ _ _ _ k L ltac:(lia)) as P.
 assert (A:(n<128)%nat /\ tag (fst(s k)) u=Z.of_nat n).
 { pose proof (bitSlice_bounds 19 26 (word (fst(s k)) (GprIqLayout.arg u))) as B.
   change (0<=tag (fst(s k)) u<128) in B. unfold n. lia. }
 destruct A as [X Y].
 pose proof (PipelineJoint.sufficient _ _ _ _ L N (proj1(PipelineCoverage.combined _ _ _ _ L N))) as T.
 destruct (NpcDeepLdIqReturn.intact _ _ _ _ L N T k n u ltac:(lia) X U E Y R ltac:(lia)) as [F [V W]].
 split;[split;[exact X|split;[exact (StqFastTypeQBHeldWaiting.window _ _ _ _ _ P (proj1 K) V)|intro D;rewrite D,Z.bits_0 in W;discriminate]]|].
 split;[exact W|].
 refine (StqFastTypeQBHeldDest.owner _ _ _ _ n k u P X _ ltac:(intros;lia)).
 refine (conj (conj (proj1 K) (Nat.le_refl k)) (conj U (conj E (conj Y (conj F _))))).
 intros r D;lia.
Qed.
Import StqFastTypeQBWakeBroadcast.
Theorem alu init env s j k i v :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 (0<k<j)%nat -> (8<=i<14)%nat -> powered (env k)=true -> v<>0 ->
 flag (fst(s k)) (id (live (lane i)))=true -> pick (fst(s k)) 7 (tag (lane i))=v ->
 exists n, StqFastTypeQBWakeStart.owner s k v n.
Proof.
 intros L N K I R V F Eq.
 set (u:=(i-8)%nat). assert (U:(u<6)%nat) by (unfold u;lia).
 replace i with (8+u)%nat in F,Eq by (unfold u;lia).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ k L ltac:(lia))) as [d H].
 destruct (issued _ _ _ _ _ _ L N K U R (StqFastTypeQBWakeEmit.launch _ _ u H U F)) as [A [P T]].
 assert (Z:StqFastTypeQBHeldDest.dest (fst(s k)) u=v).
 { clear -U Eq. do 6 (destruct u;[exact Eq|]);lia. }
 rewrite Z in T. eexists. split;[split;[split;[exact A|rewrite T;exact V]|exact T]|exact P].
Qed.
Theorem lsu init env s j k i v :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 (0<k<j)%nat -> (14<=i<18)%nat -> DutTrace.signal (env k) reset_n_id 1 1 -> v<>0 ->
 flag (fst(s k)) (id (live (lane i)))=true -> pick (fst(s k)) 7 (tag (lane i))=v ->
 exists n, StqFastTypeQBWakeStart.owner s k v n.
Proof.
 intros L N K I R V F Eq.
 destruct (NpcDeepLdIqLsuPins.elements _ I) as (r&c&e&J&W).
 pose proof (NpcDeepLdIqLsuWake.hit init env s k v c e r i (prefix _ _ _ _ k L ltac:(lia)) R V J W F Eq) as H.
 pose proof H as D. unfold ExLoadReplay.hit in D. apply andb_true_iff in D as [_ D].
 apply Z.eqb_eq in D. unfold ExLoadPackets.chosen in D.
 destruct (ExLoadPackets.route _ _ _) as [p|] eqn:Y;[|congruence].
 unfold ExLoadResponse.target_tag in D. destruct (ExLoadResponse.blocked _ _) eqn:U;[congruence|].
 set (n:=Z.to_nat (pick (fst(s k)) 7 (ExLoadResponse.number p))).
 assert (M:StateNextProducer.mem_result (fst(s k)) n v (ExLoadFinal.response (fst(s k)) c e)).
 { exists c,e,p. exact (conj J (conj H (conj Y (conj U (conj D (conj eq_refl eq_refl)))))). }
 pose proof (CsrPathIqLoadResult.active _ _ _ _ k _ _ _ L N (proj2 K) M) as A.
 pose proof (CsrPathIqLoadMatch.tag _ _ _ _ k _ _ _ L N (proj2 K) M) as E.
 exists n. split;[split;[split;[exact A|rewrite E;exact V]|exact E]|].
 exact (StqFastTypeQBWakePending.memory _ _ _ _ k _ _ _ L N (proj2 K) M).
Qed.
End PipelineWakeOwner.
