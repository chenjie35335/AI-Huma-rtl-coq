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
From Huma Require Import HumaDutGprPositiveFields HumaDutReadRoute.
Module CsrPathIqAmoAddr.
Import WbRobMask GprPositivePins GprPositiveOp.
Local Notation db := (cache ps).
Lemma wiring i : (i<8)%nat ->
 drives (side3 (port i)) 1 (VExprBinOp VBinNEq (piece (queue (GprPermitPins.port i)) 38 5) (RV.lit 5 2)).
Proof. intro I. do 8 (destruct i;[vm_compute;reflexivity|]);lia. Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma disabled l a b :
  drives_b db l 6 (band (op a) (mask6 (op b)))=true ->
  atwidth a 6 -> B (id b) false -> word st (id l)=0.
Proof.
 intros D T R. destruct (PhysicalPc.get d st H _ _ _ _ T) as [V A].
 apply (MatchFtqBus.same d st _ 6 _). split;[lia|].
 apply (compute _ _ H _ _ _ _ _ _ (GprPositiveMask.extract _ _ _ _ D)).
 apply Pack.resize_same;[lia|lia|].
 unfold ev,band,op,node,mask6,join,RV.cast. cbn [evalExpr sfbits].
 unfold rd in A. unfold PhysicalGuard.read in R. rewrite A,R.
 change (value 6 (Z.land (word st (id a) mod 2^6 mod 2^6) 0)=value 6 0).
 now rewrite Z.land_0_r.
Qed.
Lemma normal q r : atwidth q 43 -> drives (index r) 6 (sel r q) -> B (id (special r)) false ->
 good d st 6 (op (index r)) (GprPositiveFields.rd5 st q).
Proof.
 intros Q D R.
 apply (LoadLogic.mux d st H _ _ _ _ _ _ _ false 32 _ D ltac:(lia) R ltac:(split;[lia|reflexivity])).
 destruct (piece_value _ _ H _ Q 18 5 ltac:(lia) ltac:(lia) ltac:(lia)) as [V P].
 fold (GprPositiveFields.rd5 st q) in V,P. split;[lia|].
 pose proof (join_value d st 1 5 (RV.lit 1 0) _ 0 _ ltac:(lia) ltac:(lia) eq_refl P) as L.
 unfold parts in L. rewrite Zmod_0_l,Z.shiftl_0_l,Z.lor_0_l,(Z.mod_small _ _ V) in L by lia. exact L.
Qed.
Lemma address x r :
 GprPermitTree.checked (row_at cells) x -> drives (index r) 6 (sel r (queue x)) ->
 field db x r=true ->
 drives (side3 r) 1 (VExprBinOp VBinNEq (piece (queue x) 38 5) (RV.lit 5 2)) ->
 StqWrite.cut (word st (id (addr r))) 0 6=32 ->
 code st (queue x)=47 /\ B (id (valid x)) true /\ flag st (id (first r))=true /\
 pick st 5 (t (queue x) 43 38)<>2.
Proof.
 intros (Q&_ ) D A Side G. unfold field in A. cbv zeta in A.
 rewrite !andb_true_iff in A.
 destruct A as [[[[[[[[[[[[V X] S1] S2] S3] C1] C2] C3] AD] NZ] U] SP] FP].
 pose proof (opcode _ _ H _ Q _ _ X ltac:(lia)) as E.
 pose proof (pair_ok _ _ H _ _ _ _ _ C1 E (tap_bit d st H _ _ _ (GprPositiveMask.width _ _ _ S3))) as F.
 pose proof (pair_ok _ _ H _ _ _ _ _ C2 F (tap_bit d st H _ _ _ (GprPositiveMask.width _ _ _ S2))) as G1.
 pose proof (pair_ok _ _ H _ _ _ _ _ C3 G1 (tap_bit d st H _ _ _ (GprPositiveMask.width _ _ _ S1))) as R.
 assert (W:B (id (valid x)) true).
 { pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ (unary_ok _ _ _ _ V))) as O.
   destruct (flag st (id (valid x)));[exact O|].
   rewrite (disabled _ _ _ AD (width_of _ _ _ D) O) in G. discriminate. }
 assert (Z:flag st (id (special r))=true).
 { rewrite (ReadRoute.bit_value _ _ _ _ R).
   destruct (_ && _ && _ && _) eqn:K;[reflexivity|].
   rewrite (GprPositiveFields.enabled _ _ H _ _ _ _ AD (normal _ _ Q D R) W),StqWrite.cut_zero in G by lia.
   pose proof (proj1 (piece_value _ _ H _ Q 18 5 ltac:(lia) ltac:(lia) ltac:(lia))) as Y.
   fold (GprPositiveFields.rd5 st (queue x)) in Y. rewrite Z.mod_small in G by lia. lia. }
 rewrite (ReadRoute.bit_value _ _ _ _ R),!andb_true_iff in Z. destruct Z as [[[Op B0] _] _].
 split;[exact (proj1 (Z.eqb_eq _ _) Op)|]. split;[exact W|].
 split;[rewrite (ReadRoute.bit_value _ _ _ _ F),Op,B0;reflexivity|].
 intro Y. pose proof (proj2 (piece_value _ _ H _ Q 38 5 ltac:(lia) ltac:(lia) ltac:(lia))) as T.
 rewrite Y in T.
 assert (N:B (id (side3 r)) false).
 { apply (compute _ _ H _ _ _ _ _ _ Side). unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits].
   unfold ev in T. now rewrite T. }
 rewrite (ReadRoute.bit_value _ _ _ _ N) in B0. discriminate.
Qed.
End Circuit.
End CsrPathIqAmoAddr.
