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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutPc
 HumaDutStateNextRefine HumaDutStateNextOverwrite HumaDutStateNextCollision
 HumaDutArb HumaDutArbWriter HumaDutArbHistory HumaDutArbResults HumaDutArbReplay HumaDutPrfWriter.
From Huma Require Import HumaDutStateNextTimeline HumaDutStateNextVisible
 HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutWbRobOrigin HumaDutWbRobRetained
 HumaDutRobDonePhysical HumaDutRobDoneCursor HumaDutRobDonePort HumaDutMatchDispatch.
From Huma Require Import HumaDutStateNextOwner HumaDutStateNextProducer HumaDutWbRobEdge
  HumaDutWbRobAlloc HumaDutWbRobTagTrace HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutStateNextLocal HumaDutStateNextAge HumaDutStateNextInvariant
 HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite
 HumaDutWbRobEnqueue HumaDutWbRobOwned HumaDutWbRobDispatch HumaDutWbRobGeneration
 HumaDutWbRobHistory HumaDutWbRobOrdinary HumaDutRobDoneEnqueue HumaDutRobDoneRetention
 HumaDutRobDoneAllocation HumaDutRobDoneSurvivor HumaDutRobDoneHistory.
From Huma Require Import HumaDutWbRobMask HumaDutGprOrigin HumaDutGprOriginCert
 HumaDutGprOriginMatch HumaDutMatchDecode HumaDutTrapLogic HumaDutReadRoute.
From Huma Require Import HumaDutGprPermitTree.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchReplay HumaDutGprPermitEval
 HumaDutMatchPath HumaDutMatchMux HumaDutGprCommit HumaDutWb.
From Huma Require Import HumaDutGprPermitFlow HumaDutGprPermitPins HumaDutGprPermit
 HumaDutMatchRoutes HumaDutGprOriginLink HumaDutReclaim HumaDutArbKill HumaDutCsrIrq.
Import GprPermitTree GprPermitFast GprPermitEval.
From Huma Require Import HumaDutGprPositiveMask.
From Huma Require Import HumaDutGprPositivePins.
From Huma Require Import HumaDutGprPositiveBit.
From Huma Require Import HumaDutGprPositiveOp.
From Huma Require Import HumaDutGprPositiveFields.
From Huma Require Import HumaDutGprPositiveFlow HumaDutStqFastTypeFault.
From Huma Require Import HumaDutGprPositiveReplay HumaDutGprAddr HumaDutRdPlan HumaDutRdLookup
 HumaDutRdDecode HumaDutNoWrite HumaDutUpper HumaDutResultRd HumaDutLoadDecode HumaDutUValue.
From Huma Require Import HumaDutGprPositiveLookup HumaDutGprOriginCommit HumaDutFetchLine
 HumaDutExLoadReplay HumaDutChecker HumaDutCapture0.
From Huma Require Import HumaDutGprPositiveAddress HumaDutStqFastTypePf HumaDutCsrEvent HumaDutGprSplit
 HumaDutGprData HumaDutGprTrace HumaDutRobMask.
From Huma Require Import HumaDutGprPositive HumaDutStqFastTypeRetire HumaDutLdEnable
 HumaDutLdStep HumaDutRdStep HumaDutExDivRoute HumaDutWbRobExplain HumaDutWbRobExecution
 HumaDutWbRobTransition HumaDutWbRobLoadFire HumaDutWbRobFall HumaDutWbRobNonzero
 HumaDutWbRobExclusive HumaDutWbRobPacket HumaDutWbRobCommit HumaDutWbRob
 HumaDutArbIssue HumaDutArbExec HumaDutArbInteger HumaDutArbProducer HumaDutArbKill.
From Huma Require Import HumaDutStq HumaDutStqUpdate HumaDutStqWrite HumaDutRobDoneTally
 HumaDutNpcDeepPickCount HumaDutNpcDeepPickCompare HumaDutNpcDeepPickSelect HumaDutNpcDeepIqRoute HumaDutRobDoneOffers.
From Huma Require Import HumaDutGprIqCapacity HumaDutNpcDeepPickRequest HumaDutNpcDeepPickSpace HumaDutMatchFtqLogic HumaDutMatchFtqEdge HumaDutLoadAddress.
Module NpcDeepPickCapacity.
Import ReadZero NpcDeepPickSpace MatchFtqBus.
Definition available st:=word st 34778.
Definition limit st:=if Z.gtb (available st) 5 then 5 else available st.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st).
Local Notation B := (PhysicalGuard.read d st).
Lemma capped : G 7 (node 32477) (limit st).
Proof.
 assert (A:G 7 (node 34778) (available st)) by exact (PhysicalPc.get _ _ H 34778 7 268 27 ltac:(vm_compute;auto)).
 assert (T:B 32476 (Z.gtb (available st) 5)).
 { assert (P:drives (L 32476 268 420) 1 (VExprBinOp VBinGt (node 34778) (RV.lit 7 5))) by (vm_compute;reflexivity).
   apply (compute _ _ H _ _ _ _ _ _ P). destruct A as [R V].
   unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in V. rewrite V.
   change (value 1 (Z.land ((Z.b2z (Z.gtb (available st mod 2^7) 5) mod 2) mod 2) 1) =
     value 1 (Z.b2z (Z.gtb (available st) 5))).
   rewrite (Z.mod_small _ _ R). destruct (Z.gtb _ _);reflexivity. }
 assert (P:drives (L 32477 269 554) 7 (VExprCond (node 32476) (RV.lit 7 5) (node 34778))) by (vm_compute;reflexivity).
 exact (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ 5 _ P ltac:(lia) T ltac:(split;[lia|reflexivity]) A).
Qed.
Lemma bounded : limit st<=5.
Proof.
 unfold limit. rewrite Z.gtb_ltb. destruct (Z.ltb_spec 5 (available st));lia.
Qed.
Lemma room i : (5<=i<8)%nat -> B (id (ka (lane i))) (NpcDeepPickRank.rank st i <? limit st).
Proof.
 intro I. pose proof (ports _ I) as W.
 destruct W as (_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&P).
 set (x:=NpcDeepPickRank.rank st i).
 assert (T:G 4 (node (Stq.id (NpcDeepPickRank.acc i 7))) x) by exact (NpcDeepPickRank.total d st H i ltac:(lia)).
 pose proof (LoadAddress.combine d st 3 4 (RV.lit 3 0) _ 0 _ ltac:(lia) ltac:(lia) ltac:(split;[lia|reflexivity]) T) as V.
 rewrite Done.joined in V by (try lia;exact (proj1 T)).
 change (G 7 (join 7 4 (RV.lit 3 0) (node (Stq.id (NpcDeepPickRank.acc i 7)))) x) in V.
 destruct V as [X Y]. destruct capped as [C D].
 apply (compute _ _ H _ _ _ _ _ _ P). unfold ev,RV.resize,RV.cast. cbn [evalExpr].
 unfold ev in Y,D. rewrite Y,D.
 change (value 1 (Z.land ((Z.b2z ((x mod 2^7) <? (limit st mod 2^7)) mod 2) mod 2) 1) =
    value 1 (Z.b2z (x <? limit st))).
 rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ C). destruct (_ <? _);reflexivity.
Qed.
Lemma high a b c u e :
 atwidth a 1 -> atwidth b 1 -> atwidth c 1 -> atwidth u 1 -> atwidth e 1 ->
 exists x,G 5 (GprIqCapacity.five a b c u e) x /\ Z.testbit x 4=flag st (id a).
Proof.
 intros A B C D E.
 assert (pin:forall p,atwidth p 1 -> G 1 (op p) (Z.b2z (flag st (id p)))).
 { intros p P. split;[destruct (flag _ _);cbn;lia|exact (tap_bit d st H _ _ _ P)]. }
 pose proof (LoadAddress.combine d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) (pin b B) (pin c C)) as X.
 pose proof (LoadAddress.combine d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) (pin u D) (pin e E)) as Y.
 pose proof (LoadAddress.combine d st 2 2 _ _ _ _ ltac:(lia) ltac:(lia) X Y) as R.
 pose proof (LoadAddress.combine d st 1 4 _ _ _ _ ltac:(lia) ltac:(lia) (pin a A) R) as T.
 eexists. split;[exact T|].
 destruct (flag st (id a)), (flag st (id b)), (flag st (id c)), (flag st (id u)), (flag st (id e));reflexivity.
Qed.

Lemma propagate a b c P : step a b c -> Done.implies_one d st (id a) P ->
 Done.implies_one d st (id c) P.
Proof. intros [A D] Y. exact (Done.gate _ _ H _ _ _ _ _ _ _ _ Y A D). Qed.
Lemma capacity i : (5<=i<8)%nat -> RobEnqueue.active st i ->
 StqWrite.flag_of st (NpcDeepPickRequest.fire i)=true ->
 NpcDeepPickRank.rank st i < limit st.
Proof.
 intros I [_ A] O.
 destruct (ports _ I) as (a&b&c&e&f&r&s&t&u&v&C&D&E&[W T]&K&S1&S2&S3&S4&S5&M&N&_).
 set (p:=lane i) in *.
 assert (Pass:flag st (id (kaccept p))=true).
 { assert (Q:Done.implies_one d st (id (kg0 p)) (flag st (id (kaccept p))=true)).
   { exists (flag st (id (ktick p)) && flag st (id (kaccept p))). split.
     - exact (CsrIrq.land _ _ H _ _ _ _ _ _ _ T (tap_bit _ _ H _ _ _ K) (tap_bit _ _ H _ _ _ W)).
     - intro Y. exact (proj2 (proj1 (andb_true_iff _ _) Y)). }
   destruct (propagate _ _ _ _ S5 (propagate _ _ _ _ S4 (propagate _ _ _ _ S3
     (propagate _ _ _ _ S2 (propagate _ _ _ _ S1 Q))))) as [h [V L]].
   apply L. rewrite <- (ReadRoute.bit_value _ _ _ _ V),M. exact (proj1 (proj1 (andb_true_iff _ _) A)). }
 destruct (high _ _ _ _ _ a b c e f) as [x [X Bx]].
 destruct (high _ _ _ _ _ r s t u v) as [y [Y By]].
 assert (L:G 5 (RV.resize 5 (need p)) y).
 { split;[exact (proj1 Y)|]. exact (Pack.resize_same d st 5 (need p) y ltac:(lia) (proj1 Y) (proj2 Y)). }
 pose proof (wiring d st H _ _ _ _ _ _ C ltac:(lia) (invert d st 5 _ _ L)) as F.
 pose proof (wiring d st H _ _ _ _ _ _ D ltac:(lia) (set_bits d st 5 ltac:(lia) _ _ _ _ X F)) as G0.
 pose proof (GprIqCapacity.full d st H (id (kaccept p)) (ReadZero.page (kaccept p)) (idx (kaccept p)) _ _ E G0 Pass) as J.
 apply (f_equal (fun z=>Z.testbit z 4)) in J. cbn beta in J.
 rewrite Z.lor_spec,MatchFtqEdge.invert_bit,Bx,By,N in J by lia.
 change (flag st (Stq.id (NpcDeepPickRequest.fire i))=true) in O.
 unfold p in J. rewrite O,orb_false_r,(ReadRoute.bit_value _ _ _ _ (room _ I)) in J.
 apply Z.ltb_lt. exact J.
Qed.
Lemma fits i : RobEnqueue.active st i ->
 StqWrite.flag_of st (NpcDeepPickRequest.fire i)=true ->
 (Z.to_nat (NpcDeepPickRank.rank st i)<5)%nat.
Proof.
 intros A F. pose proof (proj1 A) as I. destruct (Nat.lt_ge_cases i 5).
 - unfold NpcDeepPickRank.rank. pose proof (RobTally.range (NpcDeepPickRank.req st) i). lia.
 - pose proof (capacity i ltac:(lia) A F). pose proof bounded. lia.
Qed.
End Circuit.
End NpcDeepPickCapacity.
