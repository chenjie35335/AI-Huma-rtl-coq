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

From Huma Require Import HumaDutGprIqCompare HumaDutGprIqRequest HumaDutGprIqSelect HumaDutGprOpIqRoute
 HumaDutWbRobGroup HumaDutWbRobIssue HumaDutNpcNextExpect HumaDutNpcNextCond HumaDutArbKill
 HumaDutGprIqGrant HumaDutCsrPathRowIssue HumaDutCsrPathRowLaunch HumaDutWbRobLatest HumaDutWbRobNonzero
 HumaDutStqFastTypeQBHeldRelay HumaDutStqFastTypeQBHeldSelectAlu HumaDutWbRob
 HumaDutNpcDeepLdBrLive HumaDutNpcDeepLdIssue HumaDutNpcDeepLdIqPicker HumaDutNpcDeepLdIqFree
 HumaDutNpcDeepLdFinish HumaDutNpcDeepLdDefer HumaDutFrontRetired HumaDutNpcDeepTagUnited.

Module NpcDeepLdIqInt.
Lemma taken st m p : (m<8)%nat -> GprOpIqRoute.owns st m p ->
 StqWrite.flag_of st (GprIqCompare.out m p)=true.
Proof.
 intros M [P T].
 assert (V:(((((((flag_of st (GprIqCompare.out 0%nat p)=Nat.eqb m 0%nat /\ flag_of st (GprIqCompare.out 1%nat p)=Nat.eqb m 1%nat) /\ flag_of st (GprIqCompare.out 2%nat p)=Nat.eqb m 2%nat) /\ flag_of st (GprIqCompare.out 3%nat p)=Nat.eqb m 3%nat) /\ flag_of st (GprIqCompare.out 4%nat p)=Nat.eqb m 4%nat) /\ flag_of st (GprIqCompare.out 5%nat p)=Nat.eqb m 5%nat) /\ flag_of st (GprIqCompare.out 6%nat p)=Nat.eqb m 6%nat) /\ flag_of st (GprIqCompare.out 7%nat p)=Nat.eqb m 7%nat)) by (do 7 (destruct p;[exact T|]);lia).
 destruct V as [[[[[[[A B] C] D] E] F] G] H].
 destruct m as [|[|[|[|[|[|[|[|m]]]]]]]];[exact A|exact B|exact C|exact D|exact E|exact F|exact G|exact H|lia].
Qed.
Import MatchDispatch NpcNextExpect WbRobGroup.
Definition link m:=exists q g,wired (LdOwnerOrigin.decode m) q /\ certified (LdOwnerOrigin.decode m) q g /\
 Stq.id (GprIqRequest.fire m)=ReadZero.id (fire g).
Lemma lanes_ok m:(m<8)%nat -> link m.
Proof.
 intro M. pose proof NpcNextExpect.checked as X. pose proof WbRobGroup.checked as Y.
 assert (K:forall (rs:list MatchDispatch.lane) qs gs,
   Forall2 wired rs qs -> Forall2 (fun rq g=>certified (fst rq) (snd rq) g) (combine rs qs) gs ->
   (m<List.length rs)%nat -> exists r q g,nth_error rs m=Some r /\ nth_error gs m=Some g /\ wired r q /\ certified r q g).
 { clear M X Y. induction m as [|m IH];intros rs qs gs B C T;inversion B;subst;[cbn in T;lia| |cbn in T;lia|];inversion C;subst.
   - eexists; eexists; eexists. split;[reflexivity|]. split;[reflexivity|]. split;[eassumption|assumption].
   - apply IH with (qs:=l');auto. cbn in T;lia. }
 destruct (K _ _ _ X Y M) as (r&q&g&R&G&W&D).
 assert (E:r=LdOwnerOrigin.decode m) by (symmetry;exact (nth_error_nth _ _ lane0 R)).
 subst r. exists q,g. split;[exact W|]. split;[exact D|].
 do 8 (destruct m;[injection G as <-;reflexivity|]);lia.
Qed.

Theorem excludes d st m p:observed d st -> (m<8)%nat -> GprOpIqRoute.owns st m p ->
 LdOwnerOrigin.kind_at st m=5 \/ LdOwnerOrigin.kind_at st m=18 -> False.
Proof.
 intros H M O C. pose proof (taken _ _ _ M O) as U.
 rewrite (GprIqSelect.enabled _ _ H _ _ M (proj1 O)),(GprIqRequest.active _ _ H _ M) in U.
 pose proof (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ U)))) as J.
 destruct (lanes_ok _ M) as (q&g&W&T&E).
 destruct W as (X & Y & K & _ & _ & _ & Eq & _).
 destruct T as (E4 & E5 & E6 & T1 & T2 & N18 & T3 & E19 & S0 & Fit & Neg & Int & F & L & Z & Sel & _).
 unfold LdOwnerOrigin.kind_at in C. rewrite X in C.
 change (word st (ReadZero.id (kind q))=5 \/ word st (ReadZero.id (kind q))=18) in C.
 pose proof (PhysicalPc.get _ _ H _ _ _ _ K) as V.
 pose proof (WbRobIssue.neq _ _ H _ _ _ _ E4 ltac:(lia) V) as R4.
 pose proof (WbRobIssue.neq _ _ H _ _ _ _ E5 ltac:(lia) V) as R5.
 pose proof (WbRobIssue.neq _ _ H _ _ _ _ E6 ltac:(lia) V) as R6.
 pose proof (NpcNextCond.equal _ _ H _ _ _ _ 5 _ 18 Eq ltac:(lia) V) as R18.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ T1 R4 R5) as A.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ T2 A R6) as B.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ T3 B (ArbKill.invert _ _ H _ _ _ _ _ N18 R18)) as D.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ Int D (tap_bit _ _ H _ _ _ (width_of _ _ _ Neg))) as I.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ Sel I (tap_bit _ _ H _ _ _ (width_of _ _ _ Z))) as G.
 unfold flag_of in J. rewrite E,(ReadRoute.bit_value _ _ _ _ G) in J. destruct C as [R|R];rewrite R in J;discriminate.
Qed.
End NpcDeepLdIqInt.
