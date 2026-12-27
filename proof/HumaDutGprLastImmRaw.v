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
From Huma Require Import HumaDutGprOriginCommit HumaDutSqNextReplay HumaDutSqNextDispatch
 HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutMatchPipeEdge HumaDutMatchRoutes HumaDutMatchPath
 HumaDutMatchMux HumaDutMatchReplay HumaDutWbRobRest HumaDutWbRobCapture HumaDutStq
 HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutStqFastTypeTree HumaDutStqFastTypeGate.
From Huma Require Import HumaDutStqFastTypePins.
From Huma Require Import HumaDutGprPermitTree HumaDutGprPermitPins HumaDutGprPositivePins HumaDutGprPositiveMask HumaDutGprPositiveOp.
From Huma Require Import HumaDutGprLastKind HumaDutGprLastImmVector HumaDutGprPositiveBit.
From Huma Require Import HumaDutGprLastImmPins HumaDutGprPermitEval.
Module GprLastImmRaw.
Import StqFastTypeTree StqFastTypeGate GprPositivePins MatchTree MatchExtract GprLastImmPins.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma zero x y z : pair x y z -> B (id y) false -> atwidth z 1 -> B (id x) false.
Proof. intros F E W. exact (TrapLogic.band _ _ H _ _ _ _ _ false _ F E (tap_bit _ _ H _ _ _ W)). Qed.
Lemma nz tr i k : MatchTree.well tr -> seek tr i 1 = Some (k,0) -> B k true ->
  0<=i -> i+1<=width_of_tree tr -> contents st tr<>0.
Proof.
  intros T S E I J Z.
  pose proof (extract st tr i 1 k 0 T I ltac:(lia) J S) as R.
  rewrite Z in R. unfold word in R. rewrite (proj2 (PhysicalGuard.field _ _ _ _ E)) in R.
  unfold cut,StqWrite.cut,bitSlice in R. rewrite Z.shiftr_0_l,Z.land_0_l in R. discriminate.
Qed.
Lemma reduce l tr : drives l 1 (VExprUniOp VUniOr (expr tr)) ->
  MatchTree.well tr -> contents st tr<>0 -> B (id l) true.
Proof.
  intros T W K. destruct (evaluate _ _ _ H W) as [X E].
  apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in E. rewrite E.
  change (value 1 (Z.land ((Z.b2z (negb ((contents st tr mod 2^width_of_tree tr)=?0)) mod 2) mod 2) 1)=value 1 1).
  rewrite (Z.mod_small _ _ X),(proj2 (Z.eqb_neq _ _) K). reflexivity.
Qed.
Lemma present x r tr :
  atwidth (GprPermitTree.queue x) 43 -> route (WbRobMask.cache ps) x r=true ->
  MatchTree.well tr -> seek tr 8 1=Some (id (alu r),0) -> seek tr 9 1=Some (id (mul r),0) ->
  seek tr 10 1=Some (id (divsel r),0) -> width_of_tree tr=39 ->
  code st (GprPermitTree.queue x)=51 -> contents st tr<>0.
Proof.
  intros Q T W A0 A1 A2 Width Op.
  unfold route in T. cbv zeta in T. rewrite !andb_true_iff in T.
  destruct T as [[[[[[[[[[[S R] O] E] N] A] M] U] D] F] G] J].
  pose proof (GprPositiveOp.opcode _ _ H _ Q _ _ R ltac:(lia)) as X.
  change (B (id (regsel r)) (code st (GprPermitTree.queue x)=?51)) in X. rewrite Op in X.
  change (B (id (regsel r)) true) in X.
  pose proof (GprPositiveOp.piece_value _ _ H _ Q 36 7 ltac:(lia) ltac:(lia) ltac:(lia)) as V.
  pose proof (GprPositiveOp.different _ _ H _ _ _ O V) as C.
  pose proof (GprPositiveOp.cmp _ _ H _ _ _ _ E V ltac:(lia)) as Y.
  destruct (_ =? 1) eqn:K7.
  - pose proof (GprPositiveOp.pair_ok _ _ H _ _ _ _ _ M X Y) as P.
    destruct (GprPositiveOp.piece_value _ _ H _ Q 25 1 ltac:(lia) ltac:(lia) ltac:(lia)) as [Z L].
    destruct (bool1 _ Z) as [bb T]. rewrite T in L.
    destruct bb.
    + exact (nz _ _ _ W A2 (TrapLogic.band d st H _ _ _ _ _ true true (GprPositiveMask.extract _ _ _ _ D) P L) ltac:(lia) ltac:(lia)).
    + exact (nz _ _ _ W A1 (GprPositiveOp.pair_ok _ _ H _ _ _ _ _ U P (GprPositiveOp.inv _ _ H _ _ false N L)) ltac:(lia) ltac:(lia)).
  - exact (nz _ _ _ W A0 (GprPositiveOp.pair_ok _ _ H _ _ _ _ _ A X C) ltac:(lia) ltac:(lia)).
Qed.
Lemma control q l : atwidth q 43 -> drives l 1 (test q 115) -> code st q=51 -> B (id l) false.
Proof.
  intros Q D E.
  destruct (good_tap d st H 7 (t q 43 11) ltac:(lia)
    ltac:(split;[exact Q|cbn [t offset size];lia])) as [V F].
  fold (code st q) in F. rewrite E in F. apply (compute _ _ H _ _ _ _ _ _ D).
  unfold ev,test,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in F. rewrite F. reflexivity.
Qed.
Lemma imm i : (i<8)%nat ->
 code st (queue (StqFastTypePins.port i))=51 ->
 B (id (out (pin i))) false.
Proof.
  intros I Op.
  destruct (verified i I) as (Check & Eq & C & D1 & T1 & DA & E & D2 & T2 & DB & G & Any & W & A0 & A1 & A2 & Width & Invalid & Mux & Y & Out & Ac).
  destruct (StqFastTypePins.each i I) as (Q & V & _).
  pose proof (control _ _ Q C Op) as CSR.
  assert (K:GprLastImmVector.off d st (queue (StqFastTypePins.port i)) (candidates (pin i))).
  { intros _ k [<-|[<-|[<-|[]]]].
    - exact (zero _ _ _ DA (zero _ _ _ D1 CSR T1) E).
    - exact (zero _ _ _ DB (zero _ _ _ D2 CSR T2) G).
    - rewrite Eq in Op. pose proof (present _ _ _ (proj1 (GprPermitPins.each i I))
        (proj1 (GprPositivePins.wires _ I)) W A0 A1 A2 Width Op) as D.
      pose proof (reduce _ _ Any W D) as A.
      apply (compute _ _ H _ _ _ _ _ _ Invalid).
      unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in A. rewrite A. reflexivity. }
  destruct (GprLastImmVector.vector _ _ H _ _ K Q _ V Check) as (z & Z & F).
  specialize (F Op). rewrite <- (MatchFtqBus.same _ _ _ _ _ Z) in F.
  assert (U:atwidth (root (bits (StqFastTypePins.port i))) 22).
  { destruct (bits (StqFastTypePins.port i));cbn [StqFastTypeTree.tree root] in V |- *;
    [|destruct V as (_ & _ & _ & V)|destruct V as [_ [_ V]]];exact (width_of _ _ _ V). }
  pose proof (GprPositiveBit.tap _ _ H _ _ 12 false U ltac:(lia) ltac:(lia) F) as O.
  pose proof (PhysicalPc.get d st H _ _ _ _ Y) as D.
  assert (B0:0<=0<2^1) by lia.
  exact (zero _ _ _ Out (proj2 (LoadLogic.mux _ _ H _ _ _ 1 _ _ _ false _ 0 Mux
    ltac:(lia) CSR D (conj B0 O))) Ac).
Qed.
End Circuit.
End GprLastImmRaw.
