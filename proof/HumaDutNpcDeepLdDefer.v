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
From Huma Require Import HumaDutNpcDeepLdGate HumaDutNpcDeepLdState HumaDutNpcDeepLdWindow
 HumaDutNpcDeepLdFlush HumaDutNpcDeepLdEval HumaDutLdOwnerPins HumaDutStq HumaDutStqUpdate HumaDutNpcBankCheck HumaDutResultCheck.
From Huma Require Import HumaDutNpcDeepLdWires HumaDutNpcDeepLdDeferPort HumaDutNpcDeepLdFree
 HumaDutNpcDeepLdControl HumaDutNpcDeepLdIssue HumaDutNpcDeepLdFinish HumaDutStqFastTypeQPlain
 HumaDutNpcDeepPartGeneration HumaDutWbRobTransition HumaDutWbRobFall HumaDutNpcDeepLdFlow.
Module NpcDeepLdDefer.
Import ReadZero NpcDeepLdEval NpcBankCheck NpcDeepLdWires SqNextSensors SqNextSignals.
Definition regpin k:=L k (if k<?246510 then 855%nat else 856%nat)
 (Z.to_nat (if k<?246510 then k-244851 else k-246510)).
Definition lookup q delta:=regpin (ExLoadArray.base q+delta).
Definition pinok f q delta o:=ExLoadArray.field_at q o delta 1 && widthb f (lookup q delta) 1.
Definition inv f q n delta:=drive f (wires q n) 1 (VExprUniOp VUniNot (op (lookup q delta))).
Definition testrow f n:=let q:=Z.of_nat n in
 (pinok f q 17 7 && pinok f q 20 9 && pinok f q 10 68 && pinok f q 7 69 && pinok f q 5 67) &&
 (inv f q 19 17 && (id (wires q 20)=?id (lookup q 20)) && inv f q 21 10 && inv f q 22 7 && inv f q 23 5).
Definition pages:=[4;5;855;856]%nat.
Definition maskbits:=Eval vm_compute in map (fun n=>existsb (Nat.eqb n) pages) (seq 0 857).
Lemma rows:forallb (testrow (ResultCheck.cache maskbits)) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque wires ExLoadArray.item ExLoadArray.base.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Variable q:Z.
Hypothesis Q:0<=q<64.
Variable r:SqNextSensors.sensor.
Hypothesis R:word st (Stq.id (packet r))=ExLoadArray.item st q.
Lemma field f delta o:0<=o<185 -> pinok (ResultCheck.cache f) q delta o=true ->
 PhysicalGuard.read d st (id (lookup q delta)) (field_bit st r o).
Proof.
 intros B A. destruct (andb_prop _ _ A) as [E W].
 pose proof (tap_bit _ _ H _ _ _ (width_ok _ _ _ W)) as X.
 pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ (width_ok _ _ _ W))) as T.
 unfold field_bit,StqWrite.grab,StqWrite.cut. rewrite R,(ExLoadArray.field_value st q o delta 1 1 Q E ltac:(lia) ltac:(lia)).
 change (0<=word st (ExLoadArray.base q+delta)<2^1) in T. rewrite (Z.mod_small _ _ T). exact X.
Qed.
Lemma neg f n delta b:inv (ResultCheck.cache f) q n delta=true ->
 PhysicalGuard.read d st (id (lookup q delta)) b -> PhysicalGuard.read d st (id (wires q n)) (negb b).
Proof.
 intros A B. unfold inv in A. apply drive_ok in A.
 exact (Stq.neg d st H (Stq.Pin (id (wires q n)) (ReadZero.page (wires q n)) (idx (wires q n))) _ _ A B).
Qed.
Lemma joinbit f l a b x y: wiretest (ResultCheck.cache f) l (op a) (op b)=true ->
 PhysicalGuard.read d st (id a) x -> PhysicalGuard.read d st (id b) y -> PhysicalGuard.read d st (id l) (x&&y).
Proof.
 intros A B C. unfold wiretest in A. exact (logical _ _ H _ _ _ _ _ (drive_ok _ _ _ _ A) B C).
Qed.
Lemma overlap:NpcDeepLdFree.deferred st q=true -> NpcDeepLdDeferPort.delay st r=true.
Proof.
 pose proof (proj1 (forallb_forall _ _) rows (Z.to_nat q) ltac:(apply in_seq;lia)) as J.
 unfold testrow in J. rewrite Z2Nat.id in J by lia. cbv zeta in J.
 rewrite !andb_true_iff,Z.eqb_eq in J.
 destruct J as [[[[[A B] C] D] E] [[[[F G] I] K] M]].
 pose proof (verified _ Q) as V. unfold check in V.
 pose proof (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ V)))))))))))) as C4.
 pose proof (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ V)))))))))))) as C49.
 pose proof (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ V)))))))))))) as C51.
 pose proof (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ V)))))))))))))) as C53.
 pose proof (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ V)))))))))))) as C55.
 pose proof (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ V)))))))))))) as C57.
 pose proof (field _ _ 9 ltac:(lia) B) as Spec. rewrite <-G in Spec.
 unfold wiretest in C49.
 pose proof (logical d st H _ _ _ _ _ (drive_ok _ _ _ _ C49)
   (RobFlags.bit_at _ _ H (t (wires q 18) 64 q) ltac:(split;[exact (width_ok _ _ _ C4)|cbn [t offset size];lia]))
   (neg _ _ _ _ F (field _ _ 7 ltac:(lia) A))) as U.
 pose proof (joinbit _ _ _ _ _ _ C51 U Spec) as Z0.
 pose proof (joinbit _ _ _ _ _ _ C53 Z0 (neg _ _ _ _ I (field _ _ 68 ltac:(lia) C))) as Z1.
 pose proof (joinbit _ _ _ _ _ _ C55 Z1 (neg _ _ _ _ K (field _ _ 69 ltac:(lia) D))) as Z2.
 pose proof (joinbit _ _ _ _ _ _ C57 Z2 (neg _ _ _ _ M (field _ _ 67 ltac:(lia) E))) as Z3.
 unfold NpcDeepLdFree.deferred,NpcDeepLdDeferPort.delay.
 rewrite (ReadRoute.bit_value _ _ _ _ Z3),!andb_true_iff. tauto.
Qed.
End Circuit.
Theorem clear init env s t q:DutTrace.legal init env s t -> 0<=q<64 ->
 NpcDeepLdControl.selected (fst(s t)) q -> NpcDeepLdFree.deferred (fst(s t)) q=false.
Proof.
 intros L Q (r&I&R&A&G). destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (NpcDeepLdFree.deferred _ _) eqn:D;[|reflexivity].
 pose proof (overlap _ _ H _ Q r (NpcDeepLdDeferPort.read _ _ _ _ _ _ L R) D) as V.
 rewrite (NpcDeepLdDeferPort.taken _ _ _ H I A G) in V. discriminate.
Qed.
Definition local (s:nat->IFF) j:=
 forall t,(0<t<j)%nat -> let st:=fst(s t) in
 forall q,0<=q<64 -> NpcDeepLdFlow.occupied st q /\
 forall n,LdOwnerRead.index st q=Z.of_nat n -> NpcDeepLdWindow.present s q t=true ->
 NpcDeepLdWindow.pushed s q t=false -> WbRobTransition.clears s t n ->
 ~WbRobFall.int_hit st n /\
 (NpcDeepLdControl.selected st q -> ExLoadAgUpdate.accepted st q=false).
Theorem reduce init env s j : DutTrace.legal init env s j ->
 local s j -> NpcDeepLdFinish.local s j.
Proof.
 intros L C t T q Q. destruct (C t T q Q) as [A V]. split;[|exact A].
 intros n X B Y Z0. destruct (V n X B Y Z0) as [K M]. split;[exact K|].
 intros S0. exact (conj (M S0) (clear _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ t L ltac:(lia)) Q S0)).
Qed.
Theorem fresh init env s j n : DutTrace.legal init env s j ->
 StqFastTypeQPlain.no_atomic s j -> local s j -> NpcDeepPartGeneration.fresh s j n.
Proof. intros L N A. exact (NpcDeepLdFinish.fresh _ _ _ _ _ L N (reduce _ _ _ _ L A)). Qed.
End NpcDeepLdDefer.
