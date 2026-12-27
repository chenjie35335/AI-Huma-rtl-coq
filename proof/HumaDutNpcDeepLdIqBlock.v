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
From Huma Require Import HumaDutEdge HumaDutLoadCore HumaDutReadZero HumaDutCsrIrq HumaDutReadRoute.

From Huma Require Import HumaDutWbRobRetained.
Import Bus LoadLogic ReadZero WbRobRetained.
From Huma Require Import HumaDutWbRobEnqueue HumaDutStqWrite HumaDutLdOwnerOrigin.

From Huma Require Import HumaDutNpcDeepLdWindow HumaDutStqFastTypeQPlain.
Import NpcDeepLdWindow.
From Huma Require Import HumaDutNpcDeepLdIqUnique HumaDutCsrIrq HumaDutReadRoute.

Import StqWrite.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutGprIqRequest HumaDutWbRobIssue HumaDutNpcNextExpect
 HumaDutNpcNextCond HumaDutArbKill HumaDutWbRobNonzero HumaDutNpcDeepLdBrLive HumaDutFrontRetired
 HumaDutNpcDeepTagUnited.

From Huma Require Import HumaDutNpcDeepLdIqInt HumaDutWbRobOwner.
Import WbRobRetained NpcDeepLdWindow.

From Huma Require Import HumaDutNpcDeepLdIqActiveAge HumaDutNpcDeepLdIqClash HumaDutNpcDeepLdIqSc
 HumaDutWbRobLoadFire HumaDutNpcDeepPartSource HumaDutWbRobEnqueue HumaDutNpcDeepLdWrite
 HumaDutNpcDeepLdBound.
Module NpcDeepLdIqBlock.
Import NpcNextExpect NpcDeepLdIqInt.
Lemma rejects d st m:observed d st -> (m<8)%nat -> StqWrite.flag_of st (GprIqRequest.fire m)=true ->
 LdOwnerOrigin.kind_at st m=5 \/ LdOwnerOrigin.kind_at st m=6 \/ LdOwnerOrigin.kind_at st m=18 -> False.
Proof.
 intros H M J C.
 destruct (lanes_ok _ M) as (q&g&W&T&E).
 destruct W as (X & Y & K & _ & _ & _ & Eq & _).
 destruct T as (E4 & E5 & E6 & T1 & T2 & N18 & T3 & E19 & S0 & Fit & Neg & Int & F & L & Z & Sel & _).
 unfold LdOwnerOrigin.kind_at in C. rewrite X in C.
 change (word st (ReadZero.id (kind q))=5 \/ word st (ReadZero.id (kind q))=6 \/ word st (ReadZero.id (kind q))=18) in C.
 pose proof (PhysicalPc.get _ _ H _ _ _ _ K) as V.
 pose proof (WbRobIssue.neq _ _ H _ _ _ _ E4 ltac:(lia) V) as R4.
 pose proof (WbRobIssue.neq _ _ H _ _ _ _ E5 ltac:(lia) V) as R5.
 pose proof (WbRobIssue.neq _ _ H _ _ _ _ E6 ltac:(lia) V) as R6.
 pose proof (NpcNextCond.equal _ _ H _ _ _ _ 5 _ 18 Eq ltac:(lia) V) as R18.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ T1 R4 R5) as A.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ T2 A R6) as B.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ T3 B (ArbKill.invert _ _ H _ _ _ _ _ N18 R18)) as D.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ Int D (tap_bit _ _ H _ _ _ (width_of _ _ _ Neg))) as I.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ Sel I (tap_bit _ _ H _ _ _ (width_of _ _ _ Z))) as G.
 unfold flag_of in J. rewrite E,(ReadRoute.bit_value _ _ _ _ G) in J. destruct C as [R|[R|R]];rewrite R in J;discriminate.
Qed.

Theorem excluded init env s j n t m :
 DutTrace.legal init env s (S j) -> WbRobNonzero.allocated_lane s j n t m ->
 StqWrite.flag_of (fst(s(S t))) (GprIqRequest.fire m)=true -> (n<128)%nat ->
 StqFastTypeQPlain.no_atomic s j -> NpcDeepLdIqUnique.isolated s j ->
 DutTrace.signal (env j) reset_n_id 1 1 -> ~WbRobLoadFire.claims (fst(s j)) n.
Proof.
 intros L A F N B O R C. pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof A as [[T [Y U]] V]. unfold WbRobOwner.allocated in Y.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) P ltac:(lia))) as [d H].
 apply (rejects _ _ _ H (proj1 (proj1 V)) F).
 destruct (NpcDeepPartSource.source _ _ _ _ _ P C) as [(r&q&I&X&D&G&Q&E)|S0].
 - destruct (Frame.at_edge _ _ _ _ P) as [e Z].
   pose proof (NpcDeepLdIqActiveAge.maintained _ _ _ _ _ P B O Q) as W.
   pose proof (proj1 (andb_prop _ _ (NpcDeepLdWrite.delivered _ _ _ Z Q
     (NpcDeepLdBound.response _ _ Z _ Q) (ex_intro _ r (conj I (conj X (conj D G))))))) as M.
   destruct (NpcDeepLdBrLive.previous_generation _ _ _ _ q j n L ltac:(lia) Q W M E)
    as (k&K&_&J).
   pose proof (proj2 (allocation _ _ _ _ _ _ _ P Q K E)) as A0.
   pose proof (proj1 K) as K0.
   assert (Age:k=S t).
   { destruct (Nat.lt_trichotomy k (S t)) as [Z0|[Z0|Z0]];[|exact Z0|].
     - rewrite (J (S t) ltac:(lia)) in Y. discriminate.
     - rewrite (U k ltac:(lia)) in A0. discriminate. }
   subst k. destruct (NpcDeepLdIqClash.owner _ _ _ _ _ _ _ P Q K E) as [b [B0 D0]].
   rewrite (WbRobEnqueue.same _ _ _ _ _ H B0 V) in D0. tauto.
 - destruct (NpcDeepTagUnited.shared _ _ _ _ P B (FrontRetired.pending _ _ _ _ P B)) as (_&_&W&_).
   right;left. exact (NpcDeepLdIqSc.stored _ _ _ _ _ _ _ P A N
       (NpcDeepLdIqSc.source _ _ _ _ _ P ltac:(lia) (W j ltac:(lia) R) S0)).
Qed.
End NpcDeepLdIqBlock.
