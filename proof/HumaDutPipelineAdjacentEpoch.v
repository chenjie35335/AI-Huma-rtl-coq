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
From Huma Require Import HumaDutNpcDeepIqLayout HumaDutNpcDeepIqStage HumaDutGprOpIqPacket HumaDutMatchDiagTrace.
From Huma Require Import HumaDutArbBus HumaDutExLoadBits HumaDutGprIqMask HumaDutNpcDeepBackActive HumaDutNpcDeepBackDispatch HumaDutNpcDeepBackFf HumaDutNpcDeepBackGrant HumaDutNpcDeepBackHistory HumaDutNpcDeepBackId HumaDutNpcDeepBackKeep HumaDutNpcDeepBackLeast HumaDutNpcDeepBackRead HumaDutNpcDeepBackReady HumaDutNpcDeepEpochEarlier HumaDutNpcDeepEpochUnique HumaDutNpcDeepIqActive HumaDutNpcDeepIqHistory HumaDutNpcDeepIqRead HumaDutNpcDeepIqRoute HumaDutNpcDeepIqTree HumaDutNpcDeepIqWrite HumaDutNpcDeepJointAlive HumaDutNpcDeepJointAll HumaDutNpcDeepJointBlock HumaDutNpcDeepJointLaunch HumaDutNpcDeepJointRedirect HumaDutNpcDeepJointWait HumaDutNpcDeepLaunch HumaDutNpcDeepLifeGiven HumaDutNpcDeepLifeRow HumaDutNpcDeepLifeWait HumaDutNpcDeepLifeWindow HumaDutNpcDeepPickAssignment HumaDutNpcDeepPickCapacity HumaDutNpcDeepPickCompare HumaDutNpcDeepPickCount HumaDutNpcDeepPickExclusive HumaDutNpcDeepPickOneHot HumaDutNpcDeepPickOrder HumaDutNpcDeepPickRequest HumaDutNpcDeepPickSelect HumaDutNpcDeepRelay HumaDutNpcDeepTagBits HumaDutNpcDeepTagFf HumaDutNpcDeepTagPort HumaDutNpcDeepTagStep HumaDutNpcNextOrigin HumaDutRobDoneDispatch HumaDutRobDoneExecute HumaDutRobDoneHead HumaDutRobDoneIssue HumaDutRobDoneIssueData HumaDutRobDoneLaunch HumaDutRobDoneOffers HumaDutRobDonePacket HumaDutRobDoneProgress HumaDutRobDoneRecovery HumaDutRobDoneRedirect HumaDutRobDoneSend HumaDutRobDoneTally HumaDutRobDoneWinner HumaDutStq HumaDutStqFastTypeQBClear HumaDutStqFastTypeQBDispatch HumaDutStqFastTypeQBMatrix HumaDutStqFastTypeQBOr HumaDutStqFastTypeQBTagPort HumaDutStqFastTypeQBTagReplay HumaDutStqFastTypeQBTrace HumaDutStqUpdate HumaDutLdOwnerOrigin HumaDutNpcDeepTagClaim.
Module PipelineAdjacentEpoch.

Import MatchTree MatchExtract NpcDeepIqLayout NpcDeepIqStage WbRobMask.
Inductive field_id:=Epoch.
Definition controls:=[Epoch].
Definition width (p:field_id):=match p with Epoch=>1 end.
Definition start (p:field_id):=match p with Epoch=>5 end.
Definition delta (p:field_id):=match p with Epoch=>15 end.
Definition location i p:=regcell (NpcDeepIqLayout.base i+delta p).
Definition ff_b (f:lookup_fn) i p:=
 let l:=location i p in let w:=width p in
 match f (ReadZero.page l) (idx l) with
 | Some (RV.Eqn k z true None e) =>
    (k=?id l) && (z=?w) && GprPermitFast.same e (RV.resize w (tap_expr w (t (dst (cell i)) 165 (start p))))
 | _=>false end.
Lemma certificate: let f:=cache NpcDeepIqLayout.ps in
 forallb (fun i=>forallb (ff_b f i) controls) (seq 0 32)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wired i p: (i<32)%nat ->
 Capture.ff (width p) (NpcDeepIqLayout.full (location i p) (width p)) (t (dst (cell i)) 165 (start p)).
Proof.
 intro I. destruct (verified _ I) as (_&_&_&D&_).
 assert (P:In p controls) by (unfold controls;destruct p;cbn;auto 10).
 pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) certificate i
   (proj2 (in_seq 32 0 i) ltac:(lia))) p P) as F.
 unfold ff_b in F. cbv zeta in F. rewrite cache_ok in F.
 split;[reflexivity|]. split;[destruct p;cbn [width];lia|].
 split.
 - split;[exact (width_of _ _ _ D)|].
   destruct p;cbn [width start Capture.len Capture.shifted offset size t];vm_compute;repeat constructor;discriminate.
 - change (row_at cells (ReadZero.page (location i p)) (idx (location i p))=Some
    (RV.Eqn (id (location i p)) (width p) true None
      (RV.resize (width p) (Capture.rhs (width p) (t (dst (cell i)) 165 (start p)))))).
   destruct (row_at _ _ _) as [[k w [] [u|] e]|];try discriminate.
   rewrite !andb_true_iff,!Z.eqb_eq in F. destruct F as [[-> ->] A]. rewrite (GprPermitFast.same_ok _ _ A).
   destruct p;reflexivity.
Qed.
Lemma position i p : seek (stored i) (start p) (width p)=Some (id (location i p),0).
Proof. destruct p;reflexivity. Qed.
Lemma sampled d st next i p :
 observed d st -> DutEdge.updates d st next -> (i<32)%nat ->
 cut (held next i) (start p) (width p)=cut (word st (id (dst (cell i)))) (start p) (width p).
Proof.
 intros H U I. pose proof (Capture.capture _ _ _ H U _ _ _ (wired i p I)) as X.
 assert (A:word next (id (location i p))=cut (word st (id (dst (cell i)))) (start p) (width p))
    by (destruct p;exact X).
 destruct (fields _ I) as [W N].
 unfold held. rewrite (extract _ _ (start p) (width p) _ _ W ltac:(destruct p;cbn [start];lia)
    ltac:(destruct p;cbn [width];lia) ltac:(rewrite N;destruct p;cbn [start width];lia) (position i p)).
 rewrite A. change (cut (bitSlice (word st (id (dst (cell i)))) (start p) (start p+width p)) 0 (width p)=cut (word st (id (dst (cell i)))) (start p) (width p)). rewrite (nested _ (start p) (width p) 0 (width p)) by (destruct p;cbn [start width];lia).
 now rewrite Z.add_0_r.
Qed.

Import MatchTree MatchExtract NpcDeepIqLayout NpcDeepIqStage.
Definition same (u v:Z) := forall p,cut u (start p) (width p)=cut v (start p) (width p).
Lemma metadata st a p : let z:=contents st (merged_bus a) in
 cut z (start p) (width p)=cut (word st (id (source a))) (start p) (width p).
Proof.
 intros z. unfold z,merged_bus. cbn [contents width_of_tree].
 change (cut (parts (cut (word st (id (source a))) 70 95)
   (parts (word st (id (flags32 a))) (cut (word st (id (source a))) 0 38) 32 38) 95 70)
   (start p) (width p)=cut (word st (id (source a))) (start p) (width p)).
 unfold cut at 1. rewrite StqWrite.cut_split by (destruct p;cbn [start width];lia).
 destruct p;cbn [start width].
 - change (StqWrite.cut (parts (word st (id (flags32 a))) (cut (word st (id (source a))) 0 38) 32 38) 5 1=cut (word st (id (source a))) 5 1).
   rewrite StqWrite.cut_split by lia. exact (nested (word st (id (source a))) 0 38 5 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.
Theorem step init env s j i :
 DutTrace.legal init env s (S j) -> (i<32)%nat ->
 let st:=fst (s j) in MatchDecodeBus.powered (env j)=true ->
 same (held (fst (s (S j))) i)
  (if active st i then word st (id (fresh i)) else held st i).
Proof.
 intros L I st R.
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H B]].
 destruct (DutEdge.at_edge _ _ _ _ L) as [e [J U]].
 destruct (verified _ I) as (T & W & D & F & V).
 pose proof (MatchDecodeBus.mask d st _ _ _ 165 _ _ _ H B F ltac:(lia)
   (evaluate _ _ _ H V)) as A.
 destruct (fields _ I) as [Good Width].
 pose proof (evaluate _ _ _ H Good) as Old. rewrite Width in Old.
 pose proof (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux d st H _ _ _ 165 _ _ _ _ _ _ D ltac:(lia)
   (tap_bit _ _ H _ _ _ T) (PhysicalPc.get d st H _ _ _ _ W) Old)) as M.
 intro p. rewrite (sampled _ _ _ _ _ J U I). fold st.
 rewrite A,R. pose proof (metadata st (cell i) p) as Y. rewrite M in Y. exact Y.
Qed.
Import NpcDeepIqHistory NpcDeepIqTree.
Lemma pins m : (m<8)%nat -> seek (bus m) 5 1=Some (Bus.key (MatchDispatch.f15 (LdOwnerOrigin.decode m)),0) /\ Bus.offset (MatchDispatch.f15 (LdOwnerOrigin.decode m))=None.
Proof. intro M. do 8 (destruct m;[split;reflexivity|]);lia. Qed.
Lemma stable init env s t k i :
 DutTrace.legal init env s k -> bound s t k i ->
 (forall q,(S t<=q<k)%nat -> MatchDecodeBus.powered (env q)=true) ->
 cut (held (fst(s k)) i) 5 1=cut (held (fst(s (S(S t)))) i) 5 1.
Proof.
 induction k as [|k IH]; intros L (B&I&P) R; [lia|].
 destruct (Nat.eq_dec k (S t)) as [E|N].
 - subst. reflexivity.
 - pose proof (step init env s k i L I (R k ltac:(lia)) Epoch) as C.
   rewrite (P k ltac:(lia)) in C. eapply eq_trans;[exact C|].
   apply IH;[exact (DutEdge.previous _ _ _ _ L)| |intros;apply R;lia].
   split;[lia|]. split;[exact I|]. intros;apply P;lia.
Qed.
Lemma epoch_read init env s t k m l :
 DutTrace.legal init env s k ->
 RobEnqueue.active (fst(s(S t))) m -> NpcDeepLifeGiven.branch (fst(s(S t))) m ->
 NpcDeepPickAssignment.path s t m k l ->
 cut (word (fst(s k)) (RobIssueData.channel l)) 5 1 =
 snd (LdOwnerOrigin.assigned (fst(s(S t))) m).
Proof.
 intros L B Br (i&Bound&W&Y).
 destruct (Frame.at_edge _ _ _ _ L) as [e J].
 destruct Bound as [T [I X]]. assert (A:bound s t k i) by exact (conj T (conj I X)).
 pose proof (NpcDeepLifeRow.duration _ _ _ _ _ _ L A
  (NpcDeepBackRead.current _ _ l _ J I Y)) as R.
 rewrite (showChannel l),(NpcDeepIqRead.read _ _ _ _ J (idxBound l)
    (NpcDeepPickOneHot.selected _ _ _ _ J (idxBound l) I Y)),
    (stable _ _ _ _ _ _ L A (fun q Q=>proj1 (R q Q))).
 pose proof (WbRobRetained.prefix _ _ _ _ (S(S t)) L T) as U.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ U)) as [d H].
 set (st:=fst(s(S t))) in *.
 pose proof (proj1 B) as M.
 pose proof (NpcDeepEpochUnique.fire _ _ _ H M Br) as F.
 pose proof (NpcDeepPickCapacity.fits _ _ H _ B F) as Q.
 pose proof (proj1 (RobTally.range (NpcDeepPickRank.req st) m)) as V.
 pose proof (NpcDeepPickRequest.selected d st H m _ B F Q (eq_sym (Z2Nat.id _ V))) as O.
 pose proof (NpcDeepPickOrder.selected _ _ H _ _ I Q W) as Put.
 pose proof (step _ _ _ _ _ U I (proj1 (R (S t) ltac:(lia))) Epoch) as C.
 fold st in C. rewrite (NpcDeepIqActive.fire d _ i _ H I Put) in C.
 unfold fresh in C.
 rewrite (NpcDeepIqWrite.write _ _ _ _ H I Put),(port_eq _ Q),
  (NpcDeepIqRoute.forwarded _ _ H _ _ M O) in C.
 cbn [start width] in C. rewrite GprOpIqPacket.low in C by lia.
 destruct (pins _ M) as [P D].
 rewrite (extract _ _ 5 1 _ _ (well_bus _ M) ltac:(lia) ltac:(lia)
   ltac:(rewrite (proj1 (wires _ M));lia) P) in C.
 unfold cut in C. rewrite StqWrite.cut_zero in C by lia.
 unfold LdOwnerOrigin.assigned, pick. rewrite D. exact C.
Qed.
Import RobExecute RobIssueData ArbBus RobIssue NpcDeepRelay.
Theorem epoch init env s k l n t m :
 DutTrace.legal init env s (S k) -> RobExecute.candidate (fst(s(S k))) l=true ->
 NpcDeepTagClaim.claim s k l n t m ->
 word (fst(s(S k))) (if l then 236664 else 236635) =
 snd (LdOwnerOrigin.assigned (fst(s(S t))) m).
Proof.
 intros L C [[B _] [Br [Path _]]].
 set (st:=fst(s k)).
 destruct (RobExecute.recent _ _ _ _ _ L C) as [R I].
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (DutInput.at_edge _ _ _ _ P) as [g [G [A D]]].
 pose proof (driven g st _ _ _ _ true G (eq_trans (A _ _ _ Retire.reset_row) (proj2 R))
    (good_packet l) ltac:(destruct l;vm_compute;reflexivity) (eqn_addr l)) as X.
 assert (F:register l 236635 5 1) by (destruct l;vm_compute;repeat constructor;discriminate).
 pose proof (NpcDeepRelay.fields _ _ _ _ H U X I _ _ _ F ltac:(lia) ltac:(lia) ltac:(lia)) as Z0.
 pose proof (slice d st (fresh l) 0 26 (Some (Tap (channel l) 165 (Some 0) (if l then 320 else 296) (if l then 19 else 64))) H (proj1 (ready l)) ltac:(lia) ltac:(lia)
    ltac:(rewrite fresh_width;lia) ltac:(destruct l;reflexivity)) as Mid.
 change (StqWrite.cut (val st (fresh l)) 0 26 = StqWrite.cut (word st (channel l)) 0 26) in Mid.
 fold st in Z0.
 rewrite <- (sub _ 0 26 5 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)),Mid,
   (sub _ 0 26 5 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) in Z0.
 rewrite <- (epoch_read _ _ _ _ _ _ _ P B Br Path).
 destruct l;exact Z0.
Qed.
End PipelineAdjacentEpoch.
