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
From Huma Require Import HumaDutStateNextFresh HumaDutStateNextInput HumaDutRobMask HumaDutExMulMask.
From Huma Require Import HumaDutStateNextGrant HumaDutWbRobMask.
From Huma Require Import HumaDutStateNextMuxTree HumaDutStateNextOnehot HumaDutStateNextMerge
 HumaDutStateNextMap HumaDutTrapLogic HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutStateNextMux HumaDutStateNextArray HumaDutStateNextWindow HumaDutStateNextDepth.
From Huma Require Import HumaDutResetOffers HumaDutResetDispatch HumaDutResetRename HumaDutArbBus HumaDutNpcNextCache HumaDutRobDoneOffers HumaDutRobDoneSpan HumaDutRobDoneTally HumaDutCsrIrq.
From Huma Require Import HumaDutCsrPathFreeOffer HumaDutStateNextPriority HumaDutStateNextBalance.
From Huma Require Import HumaDutCsrPathFreeValid HumaDutCsrPathFreeBlock.
From Huma Require Import HumaDutCsrPathFreeBits HumaDutCsrPathFreeOrigin HumaDutGprPermitFlow.
From Huma Require Import HumaDutCsrPathFreeReq HumaDutStateNextExclusive HumaDutCsrPathFreeTag.
Module CsrPathFreeFire.
Import CsrPathFreeBits CsrPathFreeOffer CsrPathFreeReq ResetOffers.
Definition rob i:=nth i [176958;177001;177042;177077;177106;177141;177155;177164] 0.
Definition dest_en i:=nth i [168045;168268;168373;168535;168739;168900;169056;169216] 0.
Definition rat i:=nth i [168060;168270;168374;168554;168746;168905;169063;169224] 0.
Definition fire i:=nth i [168077;168272;168387;168584;168757;168916;169075;169234] 0.
Definition ratlink i:=L (rat i) (if Nat.eqb i 7 then 532 else 531) (if Nat.eqb i 7 then 8 else 611+34*i).
Definition link i:=L (fire i) (if Nat.eqb i 0 then 534 else 535) (if Nat.eqb i 0 then 336 else 34*i-32).
Definition used st i:=flag st (fire i).
Lemma wires i:(i<8)%nat ->
 drives (L (rob i) 525 (272+2*i)) 1 (band (op (left_out (item i))) (node 223849)) /\
 drives (L (dest_en i) 527 (if Nat.eqb i 7 then 202 else 180+3*i)) 1 (band (node (rob i)) (node (GprPermitFlow.dec i))) /\
 drives (ratlink i) 1 (band (node (dest_en i)) (op (not_fp i))) /\
 drives (link i) 1 (band (node (rat i)) (node (fresh i))).
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor|]);lia. Qed.
Local Opaque NpcNextCache.cache ResetOffers.rows item.
Lemma issued d st i:observed d st -> (i<8)%nat -> used st i=true -> flag st (CsrPathFreeValid.valid i)=true.
Proof.
 intros H I. destruct (wires _ I) as (A&B&C&D).
 destruct (network _ I) as (T&E&U&J&V&K).
 destruct (row _ I) as [P [M _]].
 pose proof (proj1 (forallb_forall _ _) ResetOffers.checked _ M) as G.
 unfold ResetOffers.verify in G.
 do 4 (apply andb_true_iff in G as [G _]).
 apply andb_true_iff in G as [G E0]. apply andb_true_iff in G as [G _]. apply andb_true_iff in G as [_ L0].
 pose proof (NpcNextCache.cache_ok ResetOffers.mask cells) as OK.
 pose proof (wire_ok _ OK _ _ E0) as U0. rewrite P in U0.
 pose proof (index _ _ _ H I) as IX.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ (active st i) _ U0 IX
   (tap_bit d st H _ _ _ (NpcNextCache.width_ok _ OK _ _ L0))) as L1.
 pose proof (tap_bit d st H _ _ _ T) as M0.
 pose proof (tap_bit d st H _ _ _ (width_of _ _ _ U)) as M1.
 pose proof (tap_bit d st H _ _ _ (width_of _ _ _ V)) as M2.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ A L1 (tap_bit _ _ H 223849 453 15 ltac:(vm_compute;auto))) as R0.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ B R0 M0) as R1.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ C R1 M1) as R2.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ D R2 M2) as R3.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ E IX M0) as R4.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ J R4 M1) as R5.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ K R5 M2) as R6.
 change (flag st (id (link i))=true -> flag st (CsrPathFreeValid.valid i)=true).
 rewrite (ReadRoute.bit_value _ _ _ _ R3). intro X.
 apply (granted _ _ _ H I).
 - rewrite !andb_true_iff in X. tauto.
 - pose proof (ReadRoute.bit_value _ _ _ _ R6) as R. cbn [ReadZero.id] in R. rewrite R. rewrite !andb_true_iff in X. rewrite !andb_true_iff. destruct X as [[[[[a _] _] b] c] e]. exact (conj (conj (conj a b) c) e).
Qed.
Lemma count d st n : observed d st -> (n<=8)%nat ->
 exists hs:list nat, NoDup hs /\ Z.of_nat (List.length hs)=RobTally.tally (used st) n /\
 forall h,In h hs -> (h<8)%nat /\ exists i,(i<n)%nat /\ CsrPathFreeTag.pick st i h=true.
Proof.
 intros H. induction n as [|n IH];intro N.
 - exists []. split;[constructor|]. split;[reflexivity|intros h B;contradiction].
 - destruct (IH ltac:(lia)) as (hs&U&T&L). cbn [RobTally.tally].
   destruct (used st n) eqn:X.
   + destruct (CsrPathFreeValid.granted _ _ _ H N (issued _ _ _ H N X)) as (h&J&Y).
     exists (h::hs). split.
     * constructor;[|exact U]. intro B. destruct (L _ B) as (_&i&I&P).
       pose proof (StateNextExclusive.same_rank _ _ H h n i J N ltac:(lia)
         (proj1 (proj1 (andb_true_iff _ _) Y)) (proj1 (proj1 (andb_true_iff _ _) P))). lia.
     * split;[cbn [List.length Z.b2z];lia|]. intros a [<-|B].
       -- split;[exact J|exists n;split;[lia|exact Y]].
       -- destruct (L _ B) as (R&i&I&P). split;[exact R|exists i;split;[lia|exact P]].
   + exists hs. split;[exact U|]. split;[cbn [Z.b2z];lia|].
     intros a B. destruct (L _ B) as (R&i&I&P). split;[exact R|exists i;split;[lia|exact P]].
Qed.
Theorem bounded d st : observed d st -> RobTally.tally (used st) 8<=StateNextDepth.depth st.
Proof.
 intro H. destruct (count _ _ 8 H ltac:(lia)) as (hs&U&X&Y).
 assert (D:0<=StateNextDepth.depth st<128) by (apply Z.mod_pos_bound;lia).
 assert (S:incl hs (seq 0 (Z.to_nat (StateNextDepth.depth st)))).
 { intros h B. destruct (Y _ B) as (J&i&I&F).
   pose proof (proj1 (CsrPathFreeTag.selected _ _ H _ _ I J F)). apply in_seq;lia. }
 pose proof (NoDup_incl_length U S) as K. rewrite seq_length in K. lia.
Qed.
End CsrPathFreeFire.
