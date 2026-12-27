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

From Huma Require Import HumaDutStqFastTypeQBHeldOnceEdge.
From Huma Require Import HumaDutStqFastTypeQBHeldWaiting.
Import StqFastTypeQBHeldWaiting.

Import StqFastTypeQBHeldOnceEdge.
From Huma Require Import HumaDutStqFastTypeQBHeldSeedOwner.
From Huma Require Import HumaDutCsrPathIqLoadMatch.
From Huma Require Import HumaDutRobDoneIndex.

From Huma Require Import HumaDutStqFastTypeQBWakeStart HumaDutFrame.

From Huma Require Import HumaDutCsrPathIqPairSource HumaDutCsrPathIqPairUnique
 HumaDutRobDoneCapacity HumaDutRobDoneAllocation HumaDutRobDoneRetention HumaDutStateNextProducer
 HumaDutWbRobEdge HumaDutWbRobRetained.

Module NpcDeepLdIqBusyNoIssue.
Import StqFastTypeQBWakeStart StqFastTypeQBHeldSeedOwner CsrPathIqPairSource WbRobRetained.
Theorem none init env s t q v n :
 DutTrace.legal init env s t -> covers env s t -> (0<q<t)%nat ->
 DutTrace.signal (env q) reset_n_id 1 1 ->
 owner s q v n -> Z.testbit (RobIndex.phy_pending (fst(s(S q))) n) 0=true ->
 forall m z,~StateNextProducer.int_result (fst(s q)) m v z.
Proof.
 intros L C T R [[A X] P] Q m z I.
 assert (NZ:v<>0) by (rewrite <-X;exact (proj2 A)).
 destruct (match_at init env s t q m v z L C (proj2 T) NZ
   (CsrPathIqLoadMatch.memory init env s t q v L (proj1 C) (proj2 T) NZ) (or_introl I)) as [W Y].
 pose proof (CsrPathIqPairSource.active env _ _ _ A) as O.
 pose proof (CsrPathIqPairUnique.unique _ _ _ _ _ _ L (proj1 C) T (rst _ _ R) O m (proj1 W) (eq_trans Y (eq_sym X))) as Eq.
 subst m.
 pose proof (prefix _ _ _ _ q L ltac:(lia)) as Lq.
 destruct (Frame.at_edge _ _ _ _ Lq) as [d H].
 destruct (proj1 O) as [N [h [J B]]].
 assert (D:WbRobEdge.replaced (fst(s q)) n=false).
 { rewrite (RobRetention.replaced _ _ N).
   destruct q as [|q];[lia|]. destruct (RobCapacity.on_trace _ _ _ _ Lq) as [U V].
   exact (RobAllocation.occupied d _ H n h U V N J B). }
 pose proof (StqFastTypeQBHeldOnceEdge.cleared _ _ _ _ _ _ _ (prefix _ _ _ _ (S q) L ltac:(lia)) I D) as F.
 unfold WbRobEdge.ready in F. congruence.
Qed.
End NpcDeepLdIqBusyNoIssue.
