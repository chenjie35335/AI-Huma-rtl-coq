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
From Huma Require Import HumaDutCsrPathPendingSource HumaDutCsrPathPendingOwner HumaDutCsrPathPendingHold HumaDutCsrPathGroupDone HumaDutWbRob HumaDutWbRobExclusive.
Module CsrPathPendingControl.
Import WbRobRetained CsrPathPendingOwner.
(* Without a redirect in the cycle after the winning response only the
   concurrent issuers of that response enter the proof. *)
Definition local (s:nat->IFF) j k n :=
 (owners (fst(s j)) n /\ integer_only (fst(s j)) n) /\
 (forall p,(j<p<k)%nat -> flag (fst(s p)) 236994=true -> owners (fst(s p)) n).
Definition controls env s k n :=
 forall t m, WbRobGeneration.origin env s k n t m ->
 forall j,(S(S t)<=j<k)%nat -> WbRobTransition.clears s j n -> local s j k n.
Theorem exclusive init env s k i t m j w l r a :
 DutTrace.legal init env s (S k) -> let old:=fst(s k) in let n:=RobPhysical.index old i in
 Priority.event (env k) (env (S k)) old i -> RobFlags.kind old i=7 ->
 WbRobGeneration.origin env s k n t m -> (S(S t)<=j<k)%nat -> WbRobTransition.clears s j n ->
 CsrPathGroupDone.owns (fst(s j)) n -> local s j k n ->
 In (w,(l,r)) WbRob.mapping -> id (WbRob.completion w)=57471 ->
 a<>0 -> (forall p,(S(S t)<=p<=k)%nat -> recorded_tag (fst(s p)) n=a) ->
 WbRobExclusive.exclusive s j k a r.
Proof.
 intros L old n E K O J C G [[U X] V] I M NZ T p b y B Y Hit.
 pose proof (CsrPathPendingSource.source _ _ _ _ _ _ _
     (prefix _ _ _ _ p L ltac:(lia)) NZ Y Hit) as R.
 destruct (Nat.eq_dec p j) as [->|F].
 - split;[reflexivity|]. rewrite (mapped _ _ _ I M). exact (one _ _ _ _ _ U X G NZ (T j ltac:(lia)) R).
 - destruct (CsrPathPendingHold.blocked _ _ _ _ _ _ _ _ L E K O J C p ltac:(lia)) as [D H].
   exfalso. exact (proj1 (origin _ _ _ _ _ (V p ltac:(lia) D) NZ (T p ltac:(lia)) R) H).
Qed.
End CsrPathPendingControl.
