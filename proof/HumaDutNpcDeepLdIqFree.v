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

From Huma Require Import HumaDutNpcDeepLdIqSelector HumaDutNpcDeepLdIqIndex.
Module NpcDeepLdIqFree.
Import NpcDeepLdIqSelector NpcDeepLdIqIndex.
Definition picker st:=forall i,(i<8)%nat -> granted st (7-i)%nat=1 ->
 NpcDeepLdState.busy st (port_id st i)=false /\ forall j,(j<8)%nat ->
 granted st (7-j)%nat=1 -> port_id st i=port_id st j -> i=j.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma hit p:In p lanes -> fired st (ordinal p) ->
 flag_of st (LdOwnerMatrix.reduce (fst p))=true.
Proof.
 intros P F. destruct (proj1 (Forall_forall _ _) legal_inputs _ P) as (o&O&L).
 destruct L as (_&_&A&_&_&_&_&_&_&_&_&_&Y&Z&_).
 assert (U:at_pin (free (fst p)) 1) by
  (unfold at_pin,Frame.located;unfold drives in Y;rewrite Y;split;reflexivity).
 pose proof (Stq.conjunction _ _ H _ _ _ _ _ Z (StqWrite.flagbit _ _ H _ U)
    (StqWrite.flagbit _ _ H _ A)) as B.
 pose proof (NpcDeepLdIqForward.grant _ _ H _ P F) as E.
 unfold flag_of in E. rewrite (ReadRoute.bit_value _ _ _ _ B) in E. exact (proj2 (andb_prop _ _ E)).
Qed.
Lemma valid m:fired st m -> (Z.to_nat (rank st m)<8)%nat /\ granted st (7-Z.to_nat (rank st m))%nat=1.
Proof.
 intro F. destruct (NpcDeepLdIqForward.exists_port _ (proj1 (proj1 F))) as (p&P&J).
 rewrite <-J in F |- *. set (n:=ordinal p) in *.
 destruct (truncated _ _ H _ (proj1 (proj1 F))) as [R X].
 change (0<=rank st n<8) in R. split;[lia|].
 pose proof (read _ _ H 1 ports1 (arg n) (7-Z.to_nat (rank st n))%nat
    ltac:(lia) eq_refl (proj2 NpcDeepLdIqSelector.valid) ltac:(lia)
    ltac:(replace (7-Z.of_nat (7-Z.to_nat (rank st n))) with (rank st n) by lia;exact X)) as U.
 pose proof (proj1 (Forall_forall _ _) NpcDeepLdIqSelector.enabled p P) as W.
 pose proof (Stq.result _ _ H _ _ _ _ W (compute _ _ H _ _ _ _ _ _ W (proj2 U))) as Z0.
 pose proof (hit _ P F) as B. unfold flag_of,flag in B. rewrite Z0 in B. exact (proj1 (Z.eqb_eq _ _) B).
Qed.
Lemma unique m p:fired st m -> fired st p -> Z.to_nat (rank st m)=Z.to_nat (rank st p) -> m=p.
Proof.
 intros M P J. pose proof (proj1 (NpcDeepLdIqForward.active _ _ H _ M)) as A.
 pose proof (proj1 (NpcDeepLdIqForward.active _ _ H _ P)) as B. unfold rank in J.
 pose proof (RobTally.range (req st) m). pose proof (RobTally.range (req st) p).
 destruct (Nat.lt_trichotomy m p) as [X|[X|X]];[|exact X|].
 - pose proof (RobEnqueue.ordered _ _ _ X A). lia.
 - pose proof (RobEnqueue.ordered _ _ _ X B). lia.
Qed.
Theorem route:routed d st -> picker st -> NpcDeepLdIqFit.fit st.
Proof.
 intros U G m M. destruct (valid _ M) as [I A]. rewrite (address _ _ H _ U M).
 destruct (G _ I A) as [E K]. split;[exact E|]. intros p P X. rewrite (address _ _ H _ U P) in X.
 destruct (valid _ P) as [J B]. exact (unique _ _ M P (K _ J B X)).
Qed.
End Run.
Definition local (env:nat->State) (s:nat->IFF) j:=
 (forall u,(0<u<j)%nat -> picker (fst(s u))) /\ NpcDeepLdIqUnique.isolated s j.
Theorem reduce init env s j:DutTrace.legal init env s j ->
 local env s j -> NpcDeepLdIqFit.local env s j.
Proof.
 intros L [A B]. split;[|exact B]. intros u U.
 destruct (ExLoadMux.frame _ _ _ _ (WbRobRetained.prefix _ _ _ _ u L ltac:(lia))) as (d&H&R).
 exact (route _ _ H R (A _ U)).
Qed.
Theorem fresh init env s j n:DutTrace.legal init env s j ->
 StqFastTypeQPlain.no_atomic s j -> local env s j -> NpcDeepPartGeneration.fresh s j n.
Proof. intros L N A. exact (NpcDeepLdIqFit.fresh _ _ _ _ _ L N (reduce _ _ _ _ L A)). Qed.
End NpcDeepLdIqFree.
