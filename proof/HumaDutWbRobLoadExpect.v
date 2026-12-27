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
From Huma Require Import HumaDutWbRob HumaDutWbRobEdge HumaDutRobDoneIndex
 HumaDutRobDonePhysical HumaDutRobDonePort HumaDutRobDoneCursor HumaDutRobDoneBase HumaDutPriority
 HumaDutSqNextFields HumaDutSqNextEntries.
From Huma Require Import HumaDutWbRobRetained HumaDutWbRobTagTrace.
From Huma Require Import HumaDutWbRobHistory HumaDutArbWriter HumaDutArbHistory.
From Huma Require Import HumaDutWbRobCommit HumaDutWbRobValue.
From Huma Require Import HumaDutWbRobReply.
From Huma Require Import HumaDutWbRobExclusive.
From Huma Require Import HumaDutWbRobOrigin HumaDutWbRobPacket HumaDutWbRobAlloc
 HumaDutMatchDispatch HumaDutMatchMux HumaDutMatchPath HumaDutMatchRoutes.
From Huma Require Import HumaDutWbRobOwner.
From Huma Require Import HumaDutWbRobLatest HumaDutWbRobSource HumaDutWbRobIngress HumaDutRobDoneBank
 HumaDutRobDoneEnqueue HumaDutRobDoneAllocation HumaDutRobDoneDispatch HumaDutRobDoneRetention.
From Huma Require Import HumaDutWbRobEnqueue HumaDutRobDoneProgress HumaDutRobDoneCapacity
 HumaDutRobDoneOccupancy.
From Huma Require Import HumaDutWbRobResident.
From Huma Require Import HumaDutWbRobOwned HumaDutRobDoneHistory HumaDutRobDoneRecovery.
From Huma Require Import HumaDutWbRobGeneration.
From Huma Require Import HumaDutWbRobFinal.
From Huma Require Import HumaDutWbRobNonzero HumaDutWbRobExpected HumaDutWbRobCapture
 HumaDutWbRobTransition HumaDutRobDoneIndex HumaDutCsrIrq.
From Huma Require Import HumaDutWbRobExecution HumaDutWbRobExplain HumaDutWbRobClass
 HumaDutWbRobGroup HumaDutMatchLatch HumaDutCapture HumaDutStqWrite.
From Huma Require Import HumaDutWbRobOrdinary HumaDutNpcNextCond HumaDutNpcNextExpect.
Module WbRobLoadExpect.
Import WbRobGroup NpcNextExpect MatchDispatch.
Record gate := Gate { is_ld:link; extra:link }.
Definition route_ld q g p :=
  eq5 (is_ld p) (kind q) 5 /\ atwidth (extra p) 1 /\ lor (load g) (is_ld p) (extra p).
Definition links := [
  Gate (L 219862 2 400) (L 219864 17 345);
  Gate (L 219902 2 615) (L 219905 18 35);
  Gate (L 219943 2 836) (L 219945 18 143);
  Gate (L 219984 2 1063) (L 219986 19 44);
  Gate (L 220025 2 1296) (L 220027 19 152);
  Gate (L 220066 3 135) (L 220068 20 59);
  Gate (L 220106 3 380) (L 220109 20 167);
  Gate (L 220147 3 628) (L 220149 21 72)].
Lemma extra_paths : Forall2 (fun qg p => route_ld (fst qg) (snd qg) p)
  (List.combine routes stages) links.
Proof. do 8 (apply Forall2_cons; [vm_compute;repeat constructor;discriminate|]). constructor. Qed.
Lemma previous r : In r dispatch ->
  exists q g p, wired r q /\ certified r q g /\ route_ld q g p.
Proof.
  intro I. revert I. generalize WbRobGroup.checked NpcNextExpect.checked extra_paths.
  generalize links stages routes dispatch. intros ps xs ys zs A B. revert xs ps A.
  induction B;[contradiction|]. intros [|g gs] [|p ps] P F [<-|I]; inversion P;subst;inversion F;subst.
  - exists y,g,p. auto.
  - eapply IHB;eauto.
Qed.
Lemma expect d st r : observed d st -> In r dispatch -> pick st 5 (f21 r)=5 ->
  Z.testbit (pick st 3 (f18 r)) 0 = true.
Proof.
  intros H I K.
  destruct (previous _ I) as (q & g & p & W & V & T).
  apply (WbRobClass.mask _ _ _ _ H W).
  destruct W as [X [_ [A _]]]. rewrite X in K.
  change (word st (id (kind q))=5) in K.
  destruct T as (E & U & O).
  destruct V as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & F & _ & D & Q & L).
  pose proof (NpcNextCond.equal _ _ H _ _ _ _ 5 _ 5 E ltac:(lia) (PhysicalPc.get _ _ H _ _ _ _ A)) as R.
  rewrite K in R.
  pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ O R (tap_bit _ _ H _ _ _ U)) as Y.
  pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ D (tap_bit _ _ H _ _ _ (width_of _ _ _ F)) Y) as P.
  change (PhysicalGuard.read d st (id (with_load g)) (flag st (id (fire g)) || true)) in P.
  rewrite orb_true_r in P.
  assert (First:PhysicalGuard.read d st (id (first g)) true).
  { apply (compute _ _ H _ _ _ _ _ _ Q).
    unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr].
    unfold PhysicalGuard.read in P. rewrite P. reflexivity. }
  apply (compute _ _ H _ _ _ _ _ _ L).
  unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr].
  unfold PhysicalGuard.read in First. rewrite First. reflexivity.
Qed.
Lemma mask start env snapshots k n t m :
  DutTrace.legal start env snapshots k -> WbRobNonzero.allocated_lane snapshots k n t m ->
  StqWrite.cut (WbRobOrdinary.packet snapshots t m) 109 5 = 5 ->
  WbRobExecution.expects snapshots t m.
Proof.
  intros L [[T _] [[M _] _]] P.
  pose proof (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) as K.
  destruct (Frame.at_edge _ _ _ _ K) as [d H].
  assert (I:In (WbRobEnqueue.lane m) dispatch) by (apply nth_In;exact M).
  apply (expect _ _ _ H I).
  destruct (proj1 (Forall_forall _ _) WbRobOrdinary.latches _ I) as [X Y].
  destruct (DutEdge.at_edge _ _ _ _ K) as [e [G U]].
  rewrite (Capture.capture _ _ _ G U _ _ _ X). exact P.
Qed.
End WbRobLoadExpect.
