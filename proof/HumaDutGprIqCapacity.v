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
From Huma Require Import HumaDutMatchFtqLogic HumaDutMatchFtqEdge HumaDutLoadAddress
 HumaDutGprIqCount HumaDutGprIqSpace HumaDutRobDoneTally.
Module GprIqCapacity.
Import MatchFtqBus GprIqSpace.
Definition five a b c d e:=join 5 4 (op a) (join 4 2 (join 2 1 (op b) (op c)) (join 2 1 (op d) (op e))).
Definition data:=five (L 223667 270 394) (L 223657 190 555) (L 223647 379 171) (L 223638 379 160) (L 223628 379 148).
Definition need:=five (L 220160 67 576) (L 220155 67 588) (L 220155 67 588) (L 220151 67 587) (L 223229 114 76).
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st).
Lemma bottom a b c u e :
 atwidth a 1 -> atwidth b 1 -> atwidth c 1 -> atwidth u 1 -> atwidth e 1 ->
 exists x,G 5 (five a b c u e) x /\ Z.testbit x 0=flag st (id e).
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
Lemma full k p n a x : drives (L k p n) 1 (VExprUniOp VUniAnd a) ->
 G 5 a x -> flag st k=true -> x=31.
Proof.
 intros R [X A].
 assert (T:PhysicalGuard.read d st k (szNormS (Build_SZ x 5 false) =? -1)).
 { apply (compute _ _ H _ _ _ _ _ _ R). unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits].
   unfold ev in A. rewrite A.
   change (value 1 (Z.land ((Z.b2z (szNormS (Build_SZ x 5 false) =? -1) mod 2) mod 2) 1) =
     value 1 (Z.b2z (szNormS (Build_SZ x 5 false) =? -1))).
   destruct (_ =? -1);reflexivity. }
 rewrite (ReadRoute.bit_value _ _ _ _ T). intro Q. apply Z.eqb_eq in Q.
 change ((x mod 2^5 + 16) mod 32 - 16 = -1) in Q.
 rewrite (Z.mod_small _ _ X) in Q. change (0<=x<32) in X.
 pose proof (Z.div_mod (x+16) 32 ltac:(lia)). lia.
Qed.
Lemma low : RobEnqueue.active st 7 -> flag st 223229=true -> flag st 223628=true.
Proof.
 intros A R.
 assert (U:exists x,G 5 data x /\ Z.testbit x 0=flag st 223628)
   by (unfold data;apply bottom;vm_compute;auto).
 assert (V:exists x,G 5 need x /\ Z.testbit x 0=flag st 223229)
   by (unfold need;apply bottom;vm_compute;auto).
 destruct U as [x [X P]]. destruct V as [y [Y Q]].
 assert (C:drives (L 223668 117 696) 5 (VExprUniOp VUniNeg (RV.resize 5 need))) by (vm_compute;reflexivity).
 assert (D:drives (L 223669 380 771) 5 (VExprBinOp VBinBOr data (node 223668))) by (vm_compute;reflexivity).
 assert (E:drives (L 223670 382 254) 1 (VExprUniOp VUniAnd (node 223669))) by (vm_compute;reflexivity).
 assert (W:G 5 (RV.resize 5 need) y).
 { split;[exact (proj1 Y)|]. exact (Pack.resize_same d st 5 need y ltac:(lia) (proj1 Y) (proj2 Y)). }
 pose proof (wiring d st H _ _ _ _ _ _ C ltac:(lia) (invert d st 5 _ _ W)) as F.
 pose proof (wiring d st H _ _ _ _ _ _ D ltac:(lia) (set_bits d st 5 ltac:(lia) _ _ _ _ X F)) as G0.
 pose proof (full _ _ _ _ _ E G0 (passed _ _ H A)) as J.
 apply (f_equal (fun z=>Z.testbit z 0)) in J. cbn beta in J.
 rewrite Z.lor_spec,MatchFtqEdge.invert_bit,P,Q,R in J by lia.
 rewrite orb_false_r in J. exact J.
Qed.
Lemma fits i : RobEnqueue.active st i -> flag st (nth i [223086;223106;223127;223148;223169;223189;223209;223229] 0)=true ->
 (Z.to_nat (GprIqRank.rank st i)<7)%nat.
Proof.
 intros A R. destruct (Nat.eq_dec i 7) as [->|N].
 - pose proof (low A R) as X. rewrite (ReadRoute.bit_value _ _ _ _ (room d st H)) in X.
   apply Z.ltb_lt in X. pose proof (bounded st). lia.
 - destruct A as [I _]. unfold GprIqRank.rank. pose proof (RobTally.range (GprIqRank.req st) i). lia.
Qed.
End Circuit.
End GprIqCapacity.
