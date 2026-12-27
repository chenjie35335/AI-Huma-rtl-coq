From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPacket HumaDutRobDoneIssue
 HumaDutNpcNextHistory HumaDutNpcNextOrigin HumaDutNpcNextPort HumaDutNpcNextLife
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
From Huma Require Import HumaDutReadZero HumaDutExAluWinner HumaDutPrfEdge HumaDutPc.
From Huma Require Import HumaDutNpcDeepGate HumaDutNpcDeepRelay HumaDutExMulMask.
From Huma Require Import HumaDutNpcDeepPacket.
From Huma Require Import HumaDutNpcDeepPartWinner HumaDutNpcDeepJointOther HumaDutNpcNextLowTable HumaDutNpcNextGates
 HumaDutNpcNextOther HumaDutWbRob HumaDutWbRobSelect HumaDutWbRobLanes HumaDutWbRobLoadRows HumaDutWbRobLoadFire
 HumaDutWbRobRest HumaDutWbRobEdge HumaDutNpcDeepJointIsolation HumaDutNpcNextPending.
From Huma Require Import HumaDutNpcDeepPartLoad HumaDutExLoadMux HumaDutExLoadPaths
 HumaDutSqNextSignals HumaDutSqNextMonitors HumaDutLdOwnerLive HumaDutLdOwnerRead HumaDutLdOwnerUnique
 HumaDutLdOwnerHistory HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutSqNextDispatch HumaDutNpcNextDispatch
 HumaDutNpcNextExpect HumaDutNpcDeepJointSilent.
From Huma Require Import HumaDutExLoadArray HumaDutLdOwnerUpdate HumaDutNpcDeepLifeWindow
 HumaDutMatchDecodeBus HumaDutSqNextGeneration HumaDutPipelineOrigin HumaDutNpcDeepLdOrigin
 HumaDutExLoadAgHistory HumaDutExLoadAgUpdate HumaDutExLoadAgSelect HumaDutExLoadAgFinal HumaDutExLoadAgPath.
From Huma Require Import HumaDutExLoadPort HumaDutExLoadQueue HumaDutExLoadFinal HumaDutExLoadResponse
 HumaDutNpcDeepLdKeep HumaDutNpcDeepLdFlow HumaDutNpcDeepLdControl HumaDutExLoadBits HumaDutStq.
From Huma Require Import HumaDutNpcDeepLdMask.
From Huma Require Import HumaDutNpcDeepLdEligible HumaDutNpcDeepLdAg.
From Huma Require Import HumaDutNpcDeepLdCuts HumaDutNpcDeepLdPickMask HumaDutNpcDeepLdPickPrefix.
From Huma Require Import HumaDutNpcDeepLdPickRequest.
From Huma Require Import HumaDutNpcDeepLdPickRoute HumaDutNpcDeepLdWrite HumaDutNpcDeepLdDirect.
From Huma Require Import HumaDutNpcDeepLdBound HumaDutNpcDeepLdEval HumaDutNpcBankCheck HumaDutResultCheck.
Module NpcDeepLdResponse.
Import ReadZero NpcDeepLdEval NpcBankCheck.
Definition returning st q:=let v:=NpcDeepLdKeep.state st q in (v=?6)||(v=?8)||(v=?9).
Section Test.
Variables d st:State.
Hypothesis H:observed d st.
Lemma unequal f l a c x : test (ResultCheck.cache f) l a c=true ->
 x<>c -> 0<=c<16 -> same d st x a -> off d st (op l).
Proof.
 intros W X C T. unfold test in W. apply drive_ok in W.
 pose proof (ExLoadAgSelect.equal _ _ H (Stq.Pin (id l) (ReadZero.page l) (idx l)) 4 (op a) (RV.lit 4 c)
  x c W T ltac:(split;[lia|reflexivity])) as V.
 rewrite (proj2 (Z.eqb_neq x c) ltac:(lia)) in V. exact V.
Qed.

End Test.
Section Exclude.
Import NpcDeepLdEligible.
Lemma excluded d st q:observed d st -> 0<=q<64 -> returning st q=false ->
 Z.testbit (ArbBus.val st direct) q=false /\ Z.testbit (word st 94451) q=false.
Proof.
 intros H Q Y.
 unfold returning in Y. cbv zeta in Y. rewrite !orb_false_iff,!Z.eqb_neq in Y.
 destruct Y as [[Y6 Y8] Y9].
 pose proof checked as X. cbv zeta in X. destruct (andb_prop _ _ X) as [X1 T]. destruct (andb_prop _ _ X1) as [X2 W]. destruct (andb_prop _ _ X2) as [X3 K]. destruct (andb_prop _ _ X3) as [I J].
 pose proof (proj1 (forallb_forall _ _) T (Z.to_nat q) ltac:(apply in_seq;lia)) as V.
 unfold check in V. rewrite Z2Nat.id in V by lia. cbv zeta in V. destruct (andb_prop _ _ V) as [V0 S]. clear V. rename V0 into V.
 destruct (andb_prop _ _ V) as [V0 R]. clear V. rename V0 into V.
 destruct (andb_prop _ _ V) as [V0 P]. clear V. rename V0 into V.
 destruct (andb_prop _ _ V) as [V0 M]. clear V. rename V0 into V.
 destruct (andb_prop _ _ V) as [V0 G]. clear V. rename V0 into V.
 destruct (andb_prop _ _ V) as [V0 F]. clear V. rename V0 into V.
 destruct (andb_prop _ _ V) as [V0 E]. clear V. rename V0 into V.
 destruct (andb_prop _ _ V) as [V0 D]. clear V. rename V0 into V.
 destruct (andb_prop _ _ V) as [V0 C]. clear V. rename V0 into V.
 apply Z.eqb_eq in V. rename V into A.
 pose proof (status d st H (cur (route q)) (NpcDeepLdKeep.state st q) (width_ok _ _ _ C) ltac:(rewrite A;reflexivity)) as U.
 split.
 - exact (read _ _ _ _ _ H Q direct_ok eq_refl P (unequal _ _ H _ _ _ 9 _ E Y9 ltac:(lia) U)).
 - pose proof (read _ _ _ _ _ H Q (bus_ok _ _ J) eq_refl R (unequal _ _ H _ _ _ 6 _ F Y6 ltac:(lia) U)) as Z0.
   pose proof (read _ _ _ _ _ H Q (bus_ok _ _ K) eq_refl S
     (andr _ _ H _ _ _ _ M D (unequal _ _ H _ _ _ 8 _ G Y8 ltac:(lia) U))) as Z1.
   pose proof (ArbBus.evaluate _ _ _ H (bus_ok _ _ J)) as Y0.
   pose proof (ArbBus.evaluate _ _ _ H (bus_ok _ _ K)) as Y1.
   pose proof (ExLoadBits.drive d st H out 64 _ _ ltac:(lia) (drive_ok _ _ _ _ W)
    (ExLoadBits.disjunction d st 64 _ _ _ _
      (ExLoadBits.from_good d st 64 _ _ Y0) (ExLoadBits.from_good d st 64 _ _ Y1)) q Q) as L0.
   unfold ExLoadBits.test in L0. rewrite Z0,Z1 in L0. exact L0.
Qed.

End Exclude.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Import NpcDeepLdMask ExLoadQueue NpcDeepLdDirect.
Lemma bypass c: In c ports -> flag st (id (live_in (data c)))=true ->
 returning st (word st (id (first (data c))))=true.
Proof.
 intros I A. destruct (checked c I) as (l&a&V&D&U).
 destruct (proj1 (Forall_forall _ _) all _ I) as (_&_&W&_).
 pose proof (logical d st H _ _ _ _ _ U (RobFlags.bit_at _ _ H _ V)
   (tap_bit _ _ H _ _ _ (width_of _ _ _ D))) as T.
 rewrite (ReadRoute.bit_value _ _ _ _ T),andb_true_iff,(check _ _ H _ _ W D) in A.
 destruct (returning _ _) eqn:S;[reflexivity|].
 pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ W)) as Q.
 rewrite (proj1 (excluded d st _ H Q S)) in A. discriminate (proj2 A).
Qed.

Import NpcDeepLdPickMask NpcDeepLdPickPrefix NpcDeepLdCuts NpcDeepLdPickRequest.
Lemma encoded j: (j<4)%nat -> flag st (id (accept j))=true ->
 returning st (word st (id (encoder j)))=true.
Proof.
 intros J V. destruct (signals _ J) as (A&B&_&D).
 rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D
   (RobFlags.bit_at _ _ H _ A) (RobFlags.bit_at _ _ H _ B))), andb_true_iff in V.
 destruct V as [X _].
 change ((bitSlice (word st (id (pre j))) 63 (63+1)=?1)=true) in X.
 rewrite Reclaim.extract in X by lia.
 destruct (scheduled _ _ H _ J X) as [Q T].
 destruct (returning _ _) eqn:S;[reflexivity|].
 pose proof (proj2 (excluded d st _ H Q S)) as F.
 rewrite (passes _ _ H _ Q F _ J) in T. discriminate.
Qed.

Import NpcDeepLdPickRoute.
Definition ready xs := good d st 1 (enable xs) (bit_on st xs) /\ good d st 6 (index xs) (pos st xs) /\
 (bit_on st xs=1 -> returning st (pos st xs)=true).
Theorem chooses xs : wired xs -> ready xs.
Proof.
 induction xs as [|x ys IH].
 - intros _. unfold ready. cbn [enable index pos bit_on]. split;[split;[lia|reflexivity]|].
   split;[split;[lia|reflexivity]|discriminate].
 - intros (J&P&T&U&V&A). destruct (IH A) as (B&C&D).
   destruct (signals _ J) as (_&_&E&K).
   pose proof (logical _ _ H _ _ _ _ _ T (tap_bit _ _ H _ _ _ (width_of _ _ _ K))
     (RobFlags.bit_at _ _ H _ P)) as R.
   pose proof (mux _ _ H _ _ _ _ _ _ _ _ 1 _ U ltac:(lia) R ltac:(split;[lia|reflexivity]) B) as S0.
   pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ V ltac:(lia) R (PhysicalPc.get _ _ H _ _ _ _ E) C) as S1.
   unfold ready. cbn [enable index pos bit_on].
   rewrite (ExLoadMux.write _ _ H (avail x) _ _ (width_of _ _ _ U) (proj2 S0)),
    (ExLoadMux.write _ _ H (target x) _ _ (width_of _ _ _ V) (proj2 S1)).
   split;[exact S0|]. split;[exact S1|]. destruct (flag st (id (accept (n x))) && _) eqn:X.
   + intros _. exact (encoded _ J (proj1 (andb_prop _ _ X))).
   + exact D.
Qed.

Import NpcDeepLdBound.
Lemma route c:In c NpcDeepLdMask.ports -> flag st (id (fire c))=true ->
 returning st (address st (data c))=true.
Proof.
 intros I A. unfold address. destruct (flag st (id (live_in (data c)))) eqn:F.
 - exact (bypass c I F).
 - destruct (outputs _ I) as (x&xs&U&X&W).
   pose proof (proj1 (Forall_forall _ _) NpcDeepLdPickRoute.cert _ W) as Y.
   destruct (chooses _ Y) as (_&_&K).
   pose proof (proj1 (Forall_forall _ _) NpcDeepLdMask.all _ I) as (_&V&_).
   destruct Y as (_&_&_&Z0&_).
   rewrite (ReadRoute.bit_value _ _ _ _ (CsrIrq.lor _ _ H _ _ _ _ _ _ _ U
    (tap_bit _ _ H _ _ _ V) (tap_bit _ _ H _ _ _ (width_of _ _ _ Z0)))),F in A.
   rewrite X. apply K. apply Z.eqb_eq. exact A.
Qed.
Theorem response q : 0<=q<64 -> NpcDeepLdKeep.writing st q=true -> returning st q=true.
Proof.
 intros Q A. rewrite (NpcDeepLdWrite.actual d st H q Q) in A.
 apply existsb_exists in A. destruct A as [c [I M]].
 unfold matched in M. rewrite andb_true_iff,Z.eqb_eq in M.
 destruct M as [F <-]. exact (route _ I F).
Qed.

End Circuit.
End NpcDeepLdResponse.
