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
From Huma Require Import HumaDutGprPositiveFields HumaDutGprOpVector HumaDutGprPositiveBit HumaDutStqFastTypeEval.
From Huma Require Import HumaDutGprOpPins HumaDutGprLastKind.
Module GprOpRaw.
Import StqFastTypeTree StqFastTypeGate StqFastTypeEval GprPositivePins GprOpPins.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma rv32 : B 152380 false.
Proof.
 assert (A:B 152370 false).
 { apply (compute _ _ H 152370 1 0 465 (VExprBinOp VBinBOr (RV.lit 1 0) (RV.lit 1 0)) _
    ltac:(vm_compute;reflexivity)). reflexivity. }
 assert (C:B 152372 false).
 { apply (compute _ _ H 152372 1 13 1016 (VExprBinOp VBinBOr (node 152370) (RV.lit 1 0)) _
    ltac:(vm_compute;reflexivity)).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in A. now rewrite A. }
 apply (compute _ _ H 152380 1 57 150 (VExprBinOp VBinBOr (node 152372) (RV.lit 1 0)) _
    ltac:(vm_compute;reflexivity)).
 unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in C. now rewrite C.
Qed.
Lemma winner i : (i<8)%nat ->
 let q:=GprPermitTree.queue (GprPermitPins.port i) in
 code st q=51 -> pick st 7 (t q 43 36)<>1 ->
 GprLastKind.off d st (port i) false /\ B (id (alu (port i))) true.
Proof.
 intros I q Op NZ. pose proof (proj1 (wires _ I)) as T. pose proof (proj1 (GprPermitPins.each _ I)) as Q.
  unfold route in T. cbv zeta in T. rewrite !andb_true_iff in T.
  destruct T as [[[[[[[[[[[S R] O] E] N] A] M] U] D] F] G] J].
  pose proof (GprPositiveOp.opcode _ _ H _ Q _ _ R ltac:(lia)) as X.
  pose proof (GprPositiveOp.piece_value _ _ H _ Q 36 7 ltac:(lia) ltac:(lia) ltac:(lia)) as V.
  pose proof (GprPositiveOp.different _ _ H _ _ _ O V) as C.
  pose proof (GprPositiveOp.cmp _ _ H _ _ _ _ E V ltac:(lia)) as Y.
  fold q in V,C,X,Y.
  change (B (id (regsel (port i))) (code st q=?51)) in X.
  rewrite Op in X. rewrite (proj2 (Z.eqb_neq _ _) NZ) in C,Y.
  split;[|exact (GprPositiveOp.pair_ok _ _ H _ _ _ _ _ A X C)].
  intros k Z.
    pose proof (GprPositiveOp.pair_ok _ _ H _ _ _ _ _ M X Y) as P. rewrite andb_false_r in P.
    destruct (GprPositiveOp.piece_value _ _ H _ Q 25 1 ltac:(lia) ltac:(lia) ltac:(lia)) as [Z0 L].
    destruct (bool1 _ Z0) as [b B]. rewrite B in L.
    change ((k=?id (mul (port i))) || (k=?id (divsel (port i)))=true) in Z.
    rewrite orb_true_iff,!Z.eqb_eq in Z. destruct Z as [->| ->].
    + exact (GprPositiveOp.pair_ok _ _ H _ _ _ _ _ U P (GprPositiveOp.inv _ _ H _ _ b N L)).
    + exact (TrapLogic.band d st H _ _ _ _ _ false b (GprPositiveMask.extract _ _ _ _ D) P L).
Qed.
Lemma fields i :
 (i<8)%nat ->
 let p:=pin i in let x:=StqFastTypePins.port i in let q:=queue x in
 code st q=51 -> pick st 7 (t q 43 36)<>1 -> accepts st q=true ->
 word st (id (raw x))=3 /\ word st (id (pc p))=0 /\ word st (id (iw p))=0 /\
 word st (id (f3 p))=pick st 3 (t q 43 23) /\ word st (id (f7 p))=pick st 7 (t q 43 36).
Proof.
 intros I p x q Op NZ Accepted.
 destruct (GprOpPins.verified _ I) as (Eq & Pc & Iw & Sel & F3 & F7).
 destruct (StqFastTypePins.each _ I) as (Q & T & A & D & _).
 fold p x q in Pc,Iw,Sel,F3,F7,Eq,Q,T,A,D.
 destruct (winner i I ltac:(rewrite <- Eq;exact Op) ltac:(rewrite <- Eq;exact NZ)) as [Off Win].
 destruct (GprOpVector.checked _ I) as [Ch W].
 destruct (GprOpVector.vector d st H q _ Q Op Off Win _ T Ch) as (z & P & R & F).
 specialize (F W). unfold GprOpVector.ok,GprOpVector.low in R.
 rewrite andb_true_iff,negb_true_iff,orb_false_iff in R. destruct R as [[Lo Hi] _].
 pose proof (MatchFtqBus.same _ _ _ _ _ P) as E.
 assert (U:atwidth (root (bits x)) 22).
 { destruct (bits x);cbn [tree root] in T |- *;
   [|destruct T as (_ & _ & _ & T)|destruct T as [_ [_ T]]];exact (width_of _ _ _ T). }
 destruct (good_tap d st H 5 (t (root (bits x)) 22 17) ltac:(lia)
   ltac:(split;[exact U|cbn [t offset size];lia])) as [L G].
 pose proof (upper_ok z (proj1 P)) as B.
 assert (J:pick st 5 (t (root (bits x)) 22 17)=upper z).
 { change (bitSlice (word st (id (root (bits x)))) 17 22=upper z).
   rewrite E,bitSlice_alt by lia. unfold bitSlice',upper. rewrite Z.shiftr_div_pow2 by lia.
   unfold upper in B. rewrite Z.shiftr_div_pow2 in B by lia. exact (Z.mod_small _ _ B). }
 rewrite J in G.
 assert (V:PhysicalGuard.read d st (id (valid x)) (accepts st q)).
 { destruct (good_tap d st H 1 (t q 43 10) ltac:(lia)
      ltac:(split;[exact Q|cbn [t offset size];lia])) as [K R].
   apply (compute _ _ H _ _ _ _ _ _ A). fold q.
   unfold ev,RV.resize,RV.cast,accepts in *. cbn [evalExpr sfbits]. rewrite R.
   destruct (bool1 _ K) as [b Z]. rewrite Z. destruct b;reflexivity. }
 assert (M:good d st 5 (op (raw x)) (if accepts st q then upper z else 0)).
 { split;[destruct (accepts _ _);lia|].
   apply (compute _ _ H _ _ _ _ _ _ D).
   apply Pack.resize_same;[lia|destruct (accepts _ _);lia|].
   unfold ev,band,repeat5,op,join,node,RV.cast. cbn [evalExpr sfbits].
   unfold ev in G. unfold PhysicalGuard.read in V. rewrite G,V.
   destruct (accepts st q).
   - change (value 5 (Z.land (upper z mod 2^5 mod 2^5) (Z.ones 5))=value 5 (upper z)).
     now rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ B) by lia.
   - change (value 5 (Z.land (upper z mod 2^5 mod 2^5) 0)=value 5 0). now rewrite Z.land_0_r. }
 rewrite Accepted,F in M. rewrite Accepted in V.
 rewrite <- E in Lo,Hi.
 pose proof (GprPositiveBit.tap d st H _ _ 13 false U ltac:(lia) ltac:(lia) Hi) as Bit.
 pose proof (GprPositiveBit.tap d st H _ _ 10 false U ltac:(lia) ltac:(lia) Lo) as Fn.
 pose proof (TrapLogic.band d st H _ _ _ _ _ false true Pc Bit V) as Pc0.
 pose proof (TrapLogic.band d st H _ _ _ _ _ false true Iw rv32 V) as Iw0.
 split;[exact (MatchFtqBus.same _ _ _ _ _ M)|].
 split;[unfold word;rewrite (proj2 (PhysicalGuard.field _ _ _ _ Pc0));reflexivity|].
 split;[unfold word;rewrite (proj2 (PhysicalGuard.field _ _ _ _ Iw0));reflexivity|].
 destruct (GprPositiveOp.piece_value _ _ H _ Q 23 3 ltac:(lia) ltac:(lia) ltac:(lia)) as [N3 E3].
 destruct (GprPositiveOp.piece_value _ _ H _ Q 36 7 ltac:(lia) ltac:(lia) ltac:(lia)) as [N7 E7].
 set (u:=pick st 3 (t q 43 23)) in *. set (v:=pick st 7 (t q 43 36)) in *.
 assert (Sel3:rd d st (id (muxed p))=value 3 u).
 { apply (compute _ _ H _ _ _ _ _ _ Sel).
   apply Pack.resize_same;[lia|exact N3|]. unfold ev. cbn [evalExpr]. unfold ev in Fn,E3.
   now rewrite Fn,E3. }
 split.
 - refine (MatchFtqBus.same d st _ _ _ (conj N3 _)).
   apply (compute _ _ H _ _ _ _ _ _ F3).
   apply Pack.resize_same;[lia|exact N3|]. unfold ev,band,op,repeat3,node,join,RV.cast.
   cbn [evalExpr sfbits]. unfold rd in Sel3. unfold PhysicalGuard.read in V. rewrite Sel3,V.
   change (value 3 (Z.land (u mod 2^3 mod 2^3) (Z.ones 3))=value 3 u).
   now rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ N3) by lia.
 - refine (MatchFtqBus.same d st _ _ _ (conj N7 _)).
   apply (compute _ _ H _ _ _ _ _ _ F7).
   apply Pack.resize_same;[lia|exact N7|]. unfold ev,band,GprPositiveMask.spread7,op,node,join,RV.cast.
   cbn [evalExpr sfbits]. unfold ev in E7. unfold PhysicalGuard.read in V. rewrite E7,V.
   change (value 7 (Z.land (v mod 2^7 mod 2^7) (Z.ones 7))=value 7 v).
   now rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ N7) by lia.
Qed.
End Circuit.
End GprOpRaw.
