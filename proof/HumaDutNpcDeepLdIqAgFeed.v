From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutRetire.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.

From Huma Require Import HumaDutNpcDeepLdPulse HumaDutNpcDeepLdLine HumaDutWbRobRetained.
Import Bus ReadZero WbRobRetained.
From Huma Require Import HumaDutNpcDeepLdIqDispatch HumaDutStqWrite.

From Huma Require Import HumaDutNpcDeepLdIqDestHistory HumaDutNpcDeepLdIqDestLatch
 HumaDutNpcDeepLdIqOrigin HumaDutWbRobOwned.
From Huma Require Import HumaDutNpcDeepLdIqLifetime HumaDutNpcDeepLdIqDestDecode HumaDutPrfEdge HumaDutStqFastGate HumaDutStqDataMerge.
Module NpcDeepLdIqAgFeed.
Import NpcDeepLdIqOrigin NpcDeepLdIqDestDecode NpcDeepLdLine NpcDeepLdPulse NpcDeepLdIqDestLatch StqFastGate.
Theorem drive d st i a : observed d st -> (12<=i<16)%nat ->
 StqDataMerge.hit st a (feed i)=true ->
 exists r,In r ports /\ StqWrite.flag_of st (ok r)=true /\ word st (dest (src r))=a.
Proof.
 intros H I X.
 assert (T:i=12%nat \/ i=13%nat \/ i=14%nat \/ i=15%nat) by lia.
 destruct T as [->|[->|[->| ->]]].
 - exists lane0. split;[unfold ports;cbn [In];auto|]. split.
   + exact (granted _ _ 12 (L 34867 297 132) (L 53001 296 106) (Tap 236386 1 None 849 414) a H ltac:(vm_compute;repeat constructor;discriminate) X).
   + exact (proj1 (Z.eqb_eq _ _) (proj2 (andb_prop _ _ X))).
 - exists lane1. split;[unfold ports;cbn [In];auto|]. split.
   + exact (granted _ _ 13 (L 34866 297 65) (L 52981 296 105) (Tap 236357 1 None 849 385) a H ltac:(vm_compute;repeat constructor;discriminate) X).
   + exact (proj1 (Z.eqb_eq _ _) (proj2 (andb_prop _ _ X))).
 - exists lane2. split;[unfold ports;cbn [In];auto|]. split.
   + exact (granted _ _ 14 (L 34865 296 1023) (L 52961 296 104) (Tap 236328 1 None 849 356) a H ltac:(vm_compute;repeat constructor;discriminate) X).
   + exact (proj1 (Z.eqb_eq _ _) (proj2 (andb_prop _ _ X))).
 - exists lane3. split;[unfold ports;cbn [In];auto|]. split.
   + exact (granted _ _ 15 (L 34864 296 956) (L 52940 296 103) (Tap 236299 1 None 849 327) a H ltac:(vm_compute;repeat constructor;discriminate) X).
   + exact (proj1 (Z.eqb_eq _ _) (proj2 (andb_prop _ _ X))).
Qed.
Theorem source init env s j i a : DutTrace.legal init env s (S j) -> (12<=i<16)%nat ->
 StqDataMerge.hit (fst(s(S j))) a (feed i)=true ->
 exists h m, NpcDeepLdIqLifetime.attempt env s (S j) (addr (fst(s(S h))) m) (S h) m /\ WbRobOwned.rename s h m=a.
Proof.
 intros L I0 X0. destruct (Frame.at_edge _ _ _ _ L) as [b H0].
 destruct (drive _ _ _ _ H0 I0 X0) as (r&I&V&Tag).
 destruct (linked _ I) as [Y0 W0]. unfold StqWrite.flag_of in V. rewrite Y0 in V.
 destruct (NpcDeepLdPulse.previous _ _ _ _ _ L W0 V) as [R F].
 rewrite (NpcDeepLdIqDestLatch.latched _ _ _ I (PrfEdge.running _ _ _ _ L R) F) in Tag.
 assert (K:(0<j)%nat).
 { destruct j;[|lia]. destruct L as (a1&b1&c&d&_&_&_&_&_&Z0&_). discriminate (Retire.unique _ _ _ _ _ R Z0). }
 destruct (NpcDeepLdIqDestHistory.source _ _ _ _ _ (DutEdge.previous _ _ _ _ L) K I F) as (h&p&T&[P A]&Y&M&Data).
 assert (B:(S(S h)<=j)%nat) by (destruct T as [i1 [[B _] _]];exact B).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S h) L ltac:(lia))) as [d H].
 destruct (NpcDeepLdIqDispatch.recover _ _ _ H P A) as (m&D&O&U&Fire).
 destruct (NpcDeepLdIqOrigin.decode _ _ _ _ _ H (proj1 D) O M) as [X Z0].

 exists h,m. split.
 - unfold NpcDeepLdIqLifetime.attempt. cbn [Nat.pred]. unfold number. rewrite <- U.
   split;[lia|]. exact (conj (conj D Fire) (conj eq_refl (conj (conj P A) (conj T (conj Y R))))).
 - rewrite <- (decoded _ _ _ _ _ _ _ (prefix _ _ _ _ (S h) L ltac:(lia)) (proj1 D) O Data). exact Tag.
Qed.
End NpcDeepLdIqAgFeed.
