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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutMatchDispatch HumaDutNpcNextExpect HumaDutNpcNextCond HumaDutCsrIrq.
From Huma Require Import HumaDutWbRobGroup.
From Huma Require Import HumaDutWbRobIssue.
From Huma Require Import HumaDutWbRobClass.
From Huma Require Import HumaDutWbRobOrdinary HumaDutWbRobNonzero HumaDutWbRobEnqueue HumaDutWbRobGeneration HumaDutWbRobExecution HumaDutWbRobRetained HumaDutWbRobTransition HumaDutWbRobEdge HumaDutRobDoneIndex HumaDutStqWrite HumaDutCapture HumaDutCsrPathPendingBit HumaDutCsrPathPendingMask HumaDutCsrPathCompletion.
From Huma Require Import HumaDutStateNextProducer HumaDutExLoadResponse HumaDutExLoadReplay HumaDutExLoadFinal HumaDutExLoadPaths HumaDutExLoadPackets HumaDutWbRob HumaDutWbRobExclusive HumaDutWbRobPacket.
From Huma Require Import HumaDutCsrPathPendingSource HumaDutStateNextLocal HumaDutCsrPathGroupDone.
Module CsrPathPendingOwner.
Import WbRobRetained.
(* Only writers still active in the ROB need distinct tags. Completed
   entries and move-eliminated aliases are outside this condition. *)
Definition unique st n :=
 forall m, StateNextLocal.active st m -> recorded_tag st m=recorded_tag st n -> m=n.
Definition owners st n := StateNextLocal.issuer st /\ unique st n.
Definition integer_only st n := forall a z, a<>0 -> ~StateNextProducer.mem_result st n a z.
Lemma same st n m a z :
 owners st n -> a<>0 -> recorded_tag st n=a ->
 StateNextProducer.issued st m a z -> m=n /\ RobIndex.phy_pending st n<>0.
Proof.
 intros [I U] NZ T B. destruct (I _ _ _ B NZ) as (R&P&Tag).
 pose proof (U m (conj (StateNextProducer.bound _ _ _ _ B) (conj R P)) (eq_trans Tag (eq_sym T))) as Y.
 subst m. exact (conj eq_refl P).
Qed.
Lemma origin st n a l r :
 owners st n -> a<>0 -> recorded_tag st n=a -> CsrPathPendingSource.reply st a l r ->
 RobIndex.phy_pending st n<>0 /\ (integer_only st n ->
 exists w, In (w,(l,r)) WbRob.mapping /\ WbRob.enabled st w=true /\ WbRob.rob_idx st w=Z.of_nat n).
Proof.
 intros U NZ T [(w&I&S&D)|(m&z&M)].
 - assert (A:StateNextProducer.int_result st (Z.to_nat (WbRob.rob_idx st w)) a (ArbInteger.result st r)).
   { exists w,l,r. exact (conj I (conj S (conj D (conj eq_refl eq_refl)))). }
   destruct (same _ _ _ _ _ U NZ T (or_introl A)) as [B P].
   split;[exact P|]. intros _. exists w. split;[exact I|]. split.
   + unfold WbRobPacket.sent in S. rewrite !andb_true_iff in S. exact (proj2 (proj1 S)).
   + rewrite <- B,Z2Nat.id;[reflexivity|].
     exact (proj1 (bitSlice_bounds 101 108 (word st (id (WbRob.packet w))))).
 - destruct (same _ _ _ _ _ U NZ T (or_intror M)) as [-> P].
   split;[exact P|]. intros E. contradiction (E _ _ NZ M).
Qed.
Definition csr_route := ArbExec.Route (ArbExec.packed 53201 380 774 146)
 (L 53437 382 261) (L 53436 355 257) ArbExec.bypass (ArbExec.packed 53201 380 774 160).
Lemma mapped w l r : In (w,(l,r)) WbRob.mapping -> id (WbRob.completion w)=57471 -> r=csr_route.
Proof.
 intro I.
 assert (Q:Forall (fun p=>id (WbRob.completion (fst p))=57471 -> snd (snd p)=csr_route) WbRob.mapping).
 { do 6 (apply Forall_cons;[vm_compute;intros;first [reflexivity|discriminate]|]). constructor. }
 exact (proj1 (Forall_forall _ _) Q _ I).
Qed.
Local Opaque WbRob.mapping.
Theorem one st n a l r :
 owners st n -> integer_only st n -> CsrPathGroupDone.owns st n ->
 a<>0 -> recorded_tag st n=a -> CsrPathPendingSource.reply st a l r -> r=csr_route.
Proof.
 intros U B [_ P] NZ T R. destruct (proj2 (origin _ _ _ _ _ U NZ T R) B) as (w&M&E&Z).
 exact (mapped _ _ _ M (proj1 (P w l r M E Z))).
Qed.
End CsrPathPendingOwner.
