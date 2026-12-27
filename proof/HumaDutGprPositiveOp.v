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
Module GprPositiveOp.
Import WbRobMask GprPositivePins.
Definition writer z := z=51 \/ In z codes.
Lemma range z : writer z -> 0<=z<128 /\ z<>47.
Proof. unfold writer,codes. cbn [In]. intuition lia. Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Local Notation db := (cache ps).
Lemma pair_ok a b c x y : pair db a b c=true -> B (id b) x -> B (id c) y ->
 B (id a) (x && y).
Proof.
  intros T X Y. exact (TrapLogic.band _ _ H _ _ _ _ _ _ _ (GprPositiveMask.extract _ _ _ _ T) X Y).
Qed.
Lemma cmp l a n c : drives_b db l 1 (VExprBinOp VBinEq a (RV.lit 7 c))=true ->
  good d st 7 a n -> 0<=c<128 -> B (id l) (n =? c).
Proof.
  intros D [V E] C. apply (compute _ _ H _ _ _ _ _ _ (GprPositiveMask.extract _ _ _ _ D)).
  unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in E. rewrite E.
  change (value 1 (Z.land ((Z.b2z ((n mod 2^7) =? (c mod 2^7)) mod 2) mod 2) 1)=value 1 (Z.b2z (n=?c))).
  rewrite (Z.mod_small _ _ V), (Z.mod_small c (2^7) C). destruct (_=?_);reflexivity.
Qed.
Lemma different l a n : drives_b db l 1 (VExprBinOp VBinNEq a (RV.lit 7 1))=true ->
  good d st 7 a n -> B (id l) (negb (n =? 1)).
Proof.
  intros D [V E]. apply (compute _ _ H _ _ _ _ _ _ (GprPositiveMask.extract _ _ _ _ D)).
  unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in E. rewrite E.
  change (value 1 (Z.land ((Z.b2z (negb ((n mod 2^7) =? 1)) mod 2) mod 2) 1)=value 1 (Z.b2z (negb (n=?1)))).
  rewrite (Z.mod_small _ _ V). destruct (_=?_);reflexivity.
Qed.
Lemma inv l a b : unary db l true (neg a)=true ->
  ev d st a=value 1 (Z.b2z b) -> B (id l) (negb b).
Proof.
  intros T X. apply (compute _ _ H _ _ _ _ _ _ (unary_ok _ _ _ _ T)).
  unfold ev,uexpr,neg,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in X. rewrite X. destruct b;reflexivity.
Qed.
Variable q:link.
Hypothesis Q:atwidth q 43.
Lemma piece_value o n : 0<=o -> 0<n -> o+n<=43 -> good d st n (piece q o n) (pick st n (t q 43 o)).
Proof.
  intros O N K. apply good_tap;[exact H|exact N|split;[exact Q|cbn [t offset size];lia]].
Qed.
Lemma opcode l c : drives_b db l 1 (test q c)=true -> 0<=c<128 ->
 B (id l) (code st q =? c).
Proof. intros D C. exact (cmp _ _ _ _ D (piece_value 11 7 ltac:(lia) ltac:(lia) ltac:(lia)) C). Qed.
Lemma direct_set v ks ls :
  simple db q v ks ls=true -> In (code st q) ks ->
  exists j, member v j=true /\ B j true.
Proof.
  revert ls. induction ks as [|c us IH];intros [|l vs] T I;try contradiction;try discriminate.
  cbn [simple] in T. rewrite !andb_true_iff in T. destruct T as [[A M] D].
  destruct I as [->|I];[|exact (IH vs D I)].
  exists (id l). split;[exact M|]. pose proof (opcode _ _ A
    (proj1 (piece_value 11 7 ltac:(lia) ltac:(lia) ltac:(lia)))) as X. now rewrite Z.eqb_refl in X.
Qed.
End Circuit.
Section Route.
Variables d st:State.
Hypothesis H:observed d st.
Lemma request x r : atwidth (queue x) 43 -> route (cache ps) x r=true ->
 writer (code st (queue x)) -> exists j, member (bits x) j=true /\ PhysicalGuard.read d st j true.
Proof.
  intros Q T W. unfold route in T. cbv zeta in T. rewrite !andb_true_iff in T.
  destruct T as [[[[[[[[[[[S R] O] E] N] A] M] U] D] F] G] J].
  destruct W as [K|K];[|exact (direct_set _ _ H _ Q _ _ _ S K)].
  pose proof (opcode _ _ H _ Q _ _ R ltac:(lia)) as X. rewrite K in X.
  change (PhysicalGuard.read d st (id (regsel r)) true) in X.
  pose proof (piece_value _ _ H _ Q 36 7 ltac:(lia) ltac:(lia) ltac:(lia)) as V.
  pose proof (different _ _ H _ _ _ O V) as C.
  pose proof (cmp _ _ H _ _ _ _ E V ltac:(lia)) as Y.
  destruct (_ =? 1) eqn:K7.
  - pose proof (pair_ok _ _ H _ _ _ _ _ M X Y) as P.
    destruct (piece_value _ _ H _ Q 25 1 ltac:(lia) ltac:(lia) ltac:(lia)) as [Z L].
    destruct (bool1 _ Z) as [b B]. rewrite B in L.
    destruct b.
    + exists (id (divsel r)). split;[exact J|].
      exact (TrapLogic.band d st H _ _ _ _ _ true true (GprPositiveMask.extract _ _ _ _ D) P L).
    + exists (id (mul r)). split;[exact G|]. exact (pair_ok _ _ H _ _ _ _ _ U P (inv _ _ H _ _ false N L)).
  - exists (id (alu r)). split;[exact F|]. exact (pair_ok _ _ H _ _ _ _ _ A X C).
Qed.
End Route.
End GprPositiveOp.
