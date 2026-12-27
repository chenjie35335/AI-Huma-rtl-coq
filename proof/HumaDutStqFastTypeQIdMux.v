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
From Huma Require Import HumaDutSqNextControl HumaDutSqNextPermit HumaDutMemReadyPermit
 HumaDutStqFastTypeOpen HumaDutStqFastTypeScPath HumaDutReclaim HumaDutCsrIrq HumaDutSqNextPins
 HumaDutLoadAddress HumaDutArbBus HumaDutStqTrace HumaDutReadRoute.
From Huma Require Import HumaDutSqCursor HumaDutStqUpdate HumaDutSqNextCert HumaDutStqDataForward HumaDutArbMarks HumaDutStqDataPath HumaDutRobDoneTally.
Import Stq StqWrite.
From Huma Require Import HumaDutStqFastTypeQLink HumaDutNpcNextGates HumaDutNpcNextExpect
 HumaDutNpcNextCarry HumaDutNpcNextTable HumaDutNpcNextPort HumaDutWbRobCommit HumaDutSqNextWb
 HumaDutSqNextFields HumaDutSqNextEntries HumaDutStqFastTypeQEdge HumaDutRobDoneProgress.
From Huma Require Import HumaDutStqFastTypeQGrant HumaDutStqFastTypeQCursor HumaDutStqFastTypeQRank
 HumaDutStqFastTypeQSend HumaDutStqCommit HumaDutNpc HumaDutLdEnable HumaDutSqNextGeneration.
From Huma Require Import HumaDutStqFastTypeQOpEdge HumaDutStqFastTypeQOpLink.
From Huma Require Import HumaDutLdOwnerClass HumaDutRobDoneOffers.

From Huma Require Import HumaDutStqFastTypeQFree HumaDutMemReadyStore HumaDutMemReadyRing.


From Huma Require Import HumaDutStqArray.
From Huma Require Import HumaDutStqFastTypeQIdLayout.
From Huma Require Import HumaDutStqFastTypeQIdentity HumaDutStqFastTypeQPins.
From Huma Require Import HumaDutStqFastTypeQIdCert HumaDutStqFastTypeQHit HumaDutStqFastTypeQReverse.
Module StqFastTypeQIdMux.
Import StqUpdate StqFastTypeQIdLayout StqFastTypeQPins StqFastTypeQHit StqFastTypeQIdCert.
Local Opaque array StqUpdate.all ms.
Definition owner st i:=grab st (tags i) 5 7.
Definition contents st i:=parts (word st (id (req i)))
 (parts (parts (owner st i) (grab st (tags i) 1 1) 7 1)
   (parts (word st (id (data_pin i))) 0 32 3) 8 35) 1 43.
Lemma select st i : cut (contents st i) 36 7=owner st i.
Proof.
 unfold contents. rewrite cut_split by lia. rewrite (proj2 (Z.ltb_lt 36 43) ltac:(lia)).
 rewrite cut_split by lia. rewrite (proj2 (Z.ltb_ge 36 35) ltac:(lia)).
 rewrite cut_split by lia. rewrite (proj2 (Z.ltb_ge (36-35) 1) ltac:(lia)).
 change (cut (owner st i) 0 7=owner st i). rewrite cut_zero by lia. unfold owner,grab,cut.
 rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.mod_mod by lia. reflexivity.
Qed.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma packet i : (i<8)%nat -> good d st 44 (bus i) (contents st i).
Proof.
 intro I. destruct (pins i I) as [A B]. unfold contents,bus.
 apply (LoadAddress.combine _ _ 1 43);try lia.
 - apply (StqWrite.full _ _ H);[lia|apply request;assumption].
 - apply (LoadAddress.combine _ _ 8 35);try lia.
   + apply (LoadAddress.combine _ _ 7 1);try lia;apply (StqWrite.fragment _ _ H);try lia;assumption.
   + apply (LoadAddress.combine _ _ 32 3);try lia;[apply (StqWrite.full _ _ H);[lia|assumption]|split;[lia|reflexivity]].
Qed.
Variable q:Z.
Hypothesis Q:0<=q<64.
Definition hit i:=flag_of st (fst (ports q i)).
Definition read i:=word st (id (m q i)).
Lemma step i : (i<8)%nat ->
 read i=if hit i then contents st i else match i with O=>0|S j=>read j end.
Proof.
 intro I. pose proof (proj2 (checked q Q) i I) as T.
 assert (A:good d st 44 (prev q i) (match i with O=>0|S j=>read j end)).
 { destruct i as [|i];[split;[lia|reflexivity]|]. apply (StqWrite.full _ _ H);[lia|].
   unfold member. rewrite (proj2 (checked q Q) i ltac:(lia)). split;reflexivity. }
 exact (Stq.result _ _ H _ _ _ _ T (proj2 (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ T ltac:(lia)
   (flagbit _ _ H _ (width _ _ (proj1 (proj2 (valid_at q Q) i I)))) (packet _ I) A))).
Qed.
Lemma winning i : (i<8)%nat -> (exists j,(j<=i)%nat /\ hit j=true) ->
 exists j,(j<=i)%nat /\ hit j=true /\ read i=contents st j.
Proof.
 induction i as [|i IH];intros I [j [J V]].
 - assert (j=O) by lia. subst j. exists O. rewrite (step _ I),V. auto.
 - rewrite (step _ I). destruct (hit (S i)) eqn:E.
   + exists (S i). auto.
   + assert (B:(j<=i)%nat) by (destruct (Nat.eq_dec j (S i));[congruence|lia]).
     destruct (IH ltac:(lia) (ex_intro _ j (conj B V))) as (k&K&W&E0).
     exists k. auto with arith.
Qed.
Theorem picked : SqNextControl.fresh st q=true ->
 exists i,(i<8)%nat /\ StqFastTypeQCursor.enabled st i=true /\
   StqFastTypeQReverse.pos st i=q /\ StqFastTypeQIdentity.incoming st q=owner st i.
Proof.
 intro X. destruct (valid_at q Q) as [D C].
 destruct (StqFastTypeQReverse.some _ _ H (fun i=>fst (ports q i)) _ (fun i I=>width _ _ (proj1 (C i I))) D X) as [j [J V]].
 destruct (winning 7%nat ltac:(lia) (ex_intro _ j (conj (proj1 (Nat.lt_succ_r j 7) J) V))) as [i [I [Y W]]].
 assert (U:(i<8)%nat) by lia. destruct (C _ U) as [A B].
 unfold hit,flag_of in Y. rewrite (ReadRoute.bit_value _ _ _ _ (Stq.conjunction d st H _ _ _ _ _ A
   (flagbit d st H _ (request i U)) (StqFastTypeQReverse.compare _ _ H i q U Q B))),andb_true_iff,Z.eqb_eq in Y.
 exists i. refine (conj U (conj (proj1 Y) (conj (proj2 Y) _))).
 unfold StqFastTypeQIdentity.incoming,grab. rewrite <- (proj1 (checked q Q)). fold (read 7%nat).
 now rewrite W,select.
Qed.
End Logic.
End StqFastTypeQIdMux.
