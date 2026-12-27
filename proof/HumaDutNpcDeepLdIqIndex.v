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
From Huma Require Import HumaDutEdge HumaDutLoadCore HumaDutReadZero HumaDutMatchDecodeBus
 HumaDutRobDoneHead HumaDutRobDoneCursor HumaDutCsrIrq HumaDutReadRoute HumaDutIssueHistory HumaDutMatchPipeEdge HumaDutPipelineIssue.
From Huma Require Import HumaDutPipelineOccupancy HumaDutNpcDeepLdIqStage HumaDutNpcDeepLdIqReady HumaDutNpcDeepLdIqOcc HumaDutWbRobMask HumaDutGprPermitPins HumaDutGprPositiveMask HumaDutStq HumaDutRobFlags HumaDutReclaim HumaDutNpcBankCheck HumaDutResultCheck.
From Huma Require Import HumaDutNpcDeepLdIqLayout HumaDutNpcDeepLdIqActive HumaDutNpcDeepLdIqWrite
 HumaDutNpcDeepLdIqRead HumaDutNpcDeepLdIqOneHot HumaDutNpcDeepLdIqStay HumaDutNpcDeepLdIqPop
 HumaDutNpcDeepLdIqExclusive HumaDutNpcDeepLdIqOrder HumaDutNpcDeepLdIqAllocated HumaDutNpcDeepLdIqSingle
 HumaDutNpcDeepLdIqGrant HumaDutNpcDeepLdIqCurrent HumaDutNpcDeepLdIqEdge HumaDutNpcDeepLdIqFf
 HumaDutNpcDeepLdPulse HumaDutNpcDeepLdSample HumaDutNpcDeepLdLine HumaDutGprIqMask
 HumaDutWbRobRetained HumaDutGprOpIqPacket HumaDutMatchExtract.
Import Bus LoadLogic ReadZero NpcDeepLdIqLayout NpcDeepLdIqReady NpcDeepLdIqStage NpcDeepLdIqStay
  WbRobRetained NpcDeepLdIqEdge.
From Huma Require Import HumaDutNpcDeepLdIqHistory HumaDutNpcDeepLdIqCount HumaDutNpcDeepLdIqDispatch
 HumaDutNpcDeepLdIqTree HumaDutNpcDeepLdIqRoute HumaDutNpcDeepLdIqRequest
 HumaDutRobDoneEnqueue HumaDutRobDoneDispatch HumaDutWbRobEnqueue HumaDutStqWrite HumaDutMatchTree
 HumaDutLdOwnerOrigin HumaDutMatchDispatch HumaDutNpcDeepLdArrival HumaDutLdOwnerHistory HumaDutMatchPipeEdge.
Import NpcDeepLdIqHistory NpcDeepLdSample.
From Huma Require Import HumaDutNpcDeepLdIqOrigin HumaDutNpcDeepLdIntact HumaDutNpcDeepLdWindow HumaDutNpcDeepLdState HumaDutLdOwnerRead HumaDutWbRobTransition HumaDutWbRobFall HumaDutStqFastTypeQPlain HumaDutNpcDeepPartGeneration.
Import NpcDeepLdIqOrigin NpcDeepLdWindow NpcDeepLdIntact NpcDeepLdArrival.
From Huma Require Import HumaDutNpcDeepLdIqUnique HumaDutNpcDeepLifeWait HumaDutRobDoneGrant HumaDutCsrIrq HumaDutReadRoute.
From Huma Require Import HumaDutNpcDeepLdIqTagStep HumaDutNpcDeepLdIqLive HumaDutNpcDeepLdIqMaskPins
 HumaDutStqFastTypeQBClear HumaDutStqFastTypeQBTrace HumaDutStqFastTypeQBDispatch HumaDutStqFastTypeQBOr
 HumaDutStqFastTypeQBMatrix HumaDutRobDoneOffers HumaDutMatchFtqLogic HumaDutNpcDeepMaskBase.

From Huma Require Import HumaDutNpcDeepLdIqLifetime HumaDutNpcDeepLdArmed HumaDutExLoadAgUpdate HumaDutLdOwnerUpdate.
Import NpcDeepLdArmed.

From Huma Require Import HumaDutNpcDeepLdIqGuard HumaDutLdOwnerPins HumaDutStqUpdate
 HumaDutLdOwnerPaths HumaDutLdOwnerMux HumaDutLdOwnerEnable HumaDutLdOwnerWinner
 HumaDutLdOwnerMatrix HumaDutLdOwnerClass HumaDutLdOwnerMatrixRead HumaDutLdOwnerShift
 HumaDutLdOwnerRank HumaDutLdOwnerUnique HumaDutNpcDeepLdPosition HumaDutRobDoneTally.
Import Stq StqUpdate StqWrite LdOwnerPaths LdOwnerMux LdOwnerMatrix LdOwnerClass
 LdOwnerMatrixRead LdOwnerShift LdOwnerHistory NpcDeepLdIqGuard.

From Huma Require Import HumaDutNpcDeepLdIqSources HumaDutNpcDeepLdIqCard
 HumaDutArbMarks HumaDutStqDataForward HumaDutSqNextWaveCert HumaDutSqNextCert
 HumaDutExLoadAgSelect HumaDutRobDoneSend.

From Huma Require Import HumaDutNpcDeepLdIqForward HumaDutNpcDeepLdIqFit HumaDutExLoadMux
 HumaDutFtqPcIndex HumaDutMatchFtqLogic HumaDutPc.
Import LdOwnerRank.

From Huma Require Import HumaDutNpcDeepLdIqSelector HumaDutNpcDeepLdIqShift.
Module NpcDeepLdIqIndex.
Import NpcDeepLdIqSelector NpcDeepLdIqShift.
Lemma reverse3 d st a x:0<=x<8 ->
 ev d st a=value 3 x -> ev d st (RV.resize 4 (reverse a))=value 4 (15-x).
Proof.
 intros X A. unfold ev,reverse,join,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite A.
 assert (K : x = Z.of_nat (Z.to_nat x)) by lia.
 rewrite K. remember (Z.to_nat x) as i. do 8 (destruct i;[reflexivity|]);lia.
Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma truncated i : (i<8)%nat -> Select.good d st 3 (arg i) (rank st i).
Proof.
 intro I. destruct (LdOwnerRank.valid i 7 I ltac:(lia)) as [_ D].
 assert (K:member (row_at cells) (acc i 7) 4).
 { unfold member. unfold drives in D. cbv zeta in D. rewrite D. split;reflexivity. }
 destruct (fragment d st H _ 4 0 3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) K) as [_ V].
 assert (R:0<=rank st i<8) by (unfold rank;pose proof (RobTally.range (req st) i);lia).
 unfold grab in V. rewrite (Stq.result d st H _ _ _ _ D (proj2 (total d st H i I))),
    cut_zero,(Z.mod_small (rank st i) (2^3) R) in V by lia. exact (conj R V).
Qed.
Lemma read w xs a i:0<w<=32 -> List.length xs=8%nat -> Forall (Bus.proper w) xs ->
 (i<8)%nat -> ev d st a=value 3 (7-Z.of_nat i) ->
 Select.good d st w (RV.resize w (access w (bus w xs) a)) (nth i (map (Bus.pick st w) xs) 0).
Proof.
 intros W L X I A. destruct (Bus.available_taps d st H w xs ltac:(lia) X) as [V E].
 pose proof (Select.tree_values d st w (map (tap_expr w) xs) _ W ltac:(rewrite length_map;exact L)
  (Select.all_values _ _ _ _ V)) as P. rewrite E in P.
 assert (T:nth_error (map (Bus.pick st w) xs) i=Some (nth i (map (Bus.pick st w) xs) 0)) by (apply nth_error_nth';rewrite length_map;lia).
 split;[destruct P as (_&_&z&_&D);exact (proj1 (D _ _ T))|].
 exact (NpcDeepLdIqShift.select _ _ _ _ _ _ _ _ W I A P T).
Qed.
Theorem address m:routed d st -> fired st m ->
 NpcDeepLdIqOrigin.addr st m=port_id st (Z.to_nat (rank st m)).
Proof.
 intros U F. pose proof (proj1 (proj1 F)) as M. destruct (truncated _ M) as [Y G].
 change (0<=rank st m<8) in Y.
 destruct (wired _ M) as (T&I&C&X&A&B&D&E&K). set (r:=row_at_slot m) in *.
 pose proof (compute _ _ H _ _ _ _ _ _ T (reverse3 _ _ _ _ Y G)) as Inv.
 destruct (FtqPcIndex.valid d st (id (idx r)) 3 (rank st m) (or_introl eq_refl) Y Inv) as [P [Z0 L]].
 pose proof (compute _ _ H _ _ _ _ _ _ I L) as J.
 change (ev d st (slice (idx r) 4 0 3)=value 3 (7-rank st m)) in P.
 pose proof (read 6 indices6 (slice (idx r) 4 0 3) (Z.to_nat (rank st m))
   ltac:(lia) eq_refl (proj1 NpcDeepLdIqSelector.valid) ltac:(lia) ltac:(rewrite Z2Nat.id by lia;exact P)) as V.
 pose proof (compute _ _ H _ _ _ _ _ _ C (proj2 V)) as Raw.
 pose proof (Select.mux_value _ _ H _ _ _ _ _ _ _ _ X ltac:(lia) (proj1 V) J Raw (U _ _ _ B)) as Mid.
 pose proof (Select.mux_value _ _ H _ _ _ _ _ _ _ _ A ltac:(lia) (proj1 V) Z0 Mid (U _ _ _ D)) as Out.
 pose proof (flagbit _ _ H _ (proj1 (proj2 (NpcDeepLdIqRequest.ports _ M)))) as R.
 rewrite (proj2 F) in R.
 pose proof (LoadLogic.mux d st H _ _ _ _ _ _ _ _ _ 0 E ltac:(lia) R (conj (proj1 V) Out)
    (conj (A:=0<=0<2^6) ltac:(lia) eq_refl)) as O.
 unfold NpcDeepLdIqOrigin.addr. rewrite <-K,(Stq.result _ _ H _ _ _ _ E (proj2 O)),cut_zero by lia.
 exact (Z.mod_small _ _ (proj1 V)).
Qed.
End Run.
End NpcDeepLdIqIndex.
