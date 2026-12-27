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
From Huma Require Import HumaDutCsrPathPendingGrant HumaDutCsrPathPendingFinal HumaDutCsrPathSerialOwner HumaDutCsrPathResident HumaDutCsrPathRowHistory HumaDutCsrPathClassHistory HumaDutGprOrigin HumaDutGprLastOp HumaDutGprOpSource HumaDutGprOpFlow HumaDutGprOpSelect HumaDutWbRobCommit HumaDutRobDoneDispatch HumaDutWbRobOwned HumaDutMatchDecodeBus HumaDutRobDonePhysical HumaDutRobDonePort HumaDutRobDoneCursor HumaDutRobFlags HumaDutPriority HumaDutSqNextReplay HumaDutStqFastTypeLink.
Module CsrPathPendingHold.
Import WbRobRetained WbRobGeneration CsrPathRowHistory CsrPathResident.
Lemma seeded init env s k n t m :
 DutTrace.legal init env s k -> origin env s k n t m ->
 StqWrite.cut (WbRobOrdinary.packet s t m) 109 5=7 ->
 forall p,(S(S t)<=p<k)%nat -> head s p n.
Proof.
 intros L O K p B. destruct (held _ _ _ _ _ _ O) as (T&N&_).
 destruct O as [[_ [C U]] [A D]].
 assert (R:forall q,(S t<=q<k)%nat -> running env s q).
 { intros q Q. destruct (C q Q) as [Reset [F _]].
   split;[|exact (conj F (WbRobCommit.running _ _ _ _ (prefix _ _ _ _ q L ltac:(lia)) Reset))].
   pose proof (proj2 Reset) as X. change (sfind 2 (env q)=value 1 1) in X.
   unfold MatchDecodeBus.powered,flag,word. rewrite X. reflexivity. }
 destruct (DutEdge.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d [H Y]].
 pose proof (GprOpSource.pin _ _ _ _ GprOpFlow.Kind H Y (proj1 A)) as V.
 rewrite (proj2 (proj2 (GprOpSource.metadata _ (proj1 A)))) in V.
 destruct (CsrPathSerialOwner.inserted _ _ _ _ _ (prefix _ _ _ _ _ L T)
   (R (S t) ltac:(lia)) A (eq_trans V K) K) as (x&_&Hd&_&_&E).
 assert (x=n) by lia. subst x.
 exact (proj1 (CsrPathSerialOwner.stable _ _ _ t _ _ (prefix _ _ _ _ p L ltac:(lia)) (proj1 B) N Hd
     (fun q Q=>R q ltac:(lia)) (proj1 (R p ltac:(lia))))).
Qed.
Theorem blocked init env s k i t m j :
 DutTrace.legal init env s (S k) -> let old:=fst(s k) in let n:=RobPhysical.index old i in
 Priority.event (env k) (env (S k)) old i -> RobFlags.kind old i=7 ->
 origin env s k n t m -> (S(S t)<=j<k)%nat -> WbRobTransition.clears s j n ->
 forall p,(j<p<k)%nat -> flag (fst(s p)) 236994=true /\ RobIndex.phy_pending (fst(s p)) n=0.
Proof.
 intros L old n E K O J C p B. pose proof (DutEdge.previous _ _ _ _ L) as U.
 destruct (RobPhysical.event _ _ _ _ _ L E) as [I _].
 pose proof (proj1 (proj2 (held _ _ _ _ _ _ O))) as N.
 pose proof (proj1 (CsrPathCompletion.seed _ _ _ _ _ _ _ U O)) as A.
 assert (D:StqWrite.cut (WbRobOrdinary.packet s t m) 109 5=7).
 { assert (M:StqFastTypeLink.kind (GprOrigin.source s k i)=7).
   { pose proof (proj1 (proj2 (SqNextReplay.event _ _ _ _ _ L E))) as W.
     destruct k as [|k];[lia|]. rewrite <- (StqFastTypeLink.selected _ _ _ _ _ U I),<-W. exact K. }
   assert (Y:GprOrigin.replay s k n<>0).
   { change (GprOrigin.source s k i<>0). intro Z0. rewrite Z0 in M. discriminate. }
   rewrite <- (GprLastOp.allocated _ _ _ _ _ _ _ U N A Y). exact M. }
 assert (M:CsrPathPendingFinal.main s t m) by (unfold CsrPathPendingFinal.main;rewrite D;reflexivity).
 pose proof (proj2 (CsrPathClassHistory.decoded _ _ _ _ _ L E K) _ _ A) as F.
 pose proof (CsrPathPendingFinal.cleared _ _ _ _ _ _ _ _ U O F M J C p ltac:(lia)) as Q.
 split;[|exact Q].
 pose proof (prefix _ _ _ _ p U ltac:(lia)) as P. destruct (Frame.at_edge _ _ _ _ P) as [d H].
 pose proof (seeded _ _ _ _ _ _ _ U O D p ltac:(lia)) as Hd.
 pose proof (selected _ _ _ _ _ P Hd) as W. destruct Hd as (X&T&_).
 refine (CsrPathPendingGrant.ready _ _ H W T _ (proj1 (proj2 (proj1 (proj2 (proj1 O)) p ltac:(lia))))).
 destruct p;[lia|]. rewrite (RobPhysical.pending _ _ 0%nat H (RobCursor.on_trace _ _ _ _ P) ltac:(lia)).
 unfold RobPhysical.index,RobPort.address. assert (J0:0<=Z.of_nat n<128) by lia. rewrite X,Z.add_0_r,(Z.mod_small _ _ J0),Nat2Z.id. exact Q.
Qed.
End CsrPathPendingHold.
