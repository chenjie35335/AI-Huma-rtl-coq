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
From Huma Require Import HumaDutGprIqLayout HumaDutGprIqStage HumaDutGprIqFf HumaDutGprOpIqPacket HumaDutMatchDiagTrace.
Module GprIqEdge.
Import MatchTree MatchExtract GprIqLayout GprIqStage GprIqFf.
Lemma join x y a b c : 0<=a -> 0<b -> 0<c ->
 cut x a b=cut y a b -> cut x (a+b) c=cut y (a+b) c -> cut x a (b+c)=cut y a (b+c).
Proof.
 intros A B C X Y. unfold cut,StqWrite.cut in *. apply Z.bits_inj. intro i.
 rewrite !MatchDiagTrace.slice_bits by lia.
 destruct ((i<?0)||(b+c<=?i)) eqn:R;[reflexivity|].
 rewrite orb_false_iff,Z.ltb_ge,Z.leb_gt in R.
 destruct (Z_lt_ge_dec i b).
 - apply (f_equal (fun z=>Z.testbit z i)) in X. cbv beta in X.
   rewrite !MatchDiagTrace.slice_bits in X by lia.
   now rewrite (proj2 (Z.ltb_ge _ _) (proj1 R)),(proj2 (Z.leb_gt b i) ltac:(lia)) in X.
 - apply (f_equal (fun z=>Z.testbit z (i-b))) in Y. cbv beta in Y.
   rewrite !MatchDiagTrace.slice_bits in Y by lia.
   rewrite (proj2 (Z.ltb_ge (i-b) 0) ltac:(lia)),(proj2 (Z.leb_gt c (i-b)) ltac:(lia)) in Y.
   now replace (i-b+(a+b)) with (i+a) in Y by lia.
Qed.
Lemma zipper u v :
 (forall p, cut u (start p) (width p)=cut v (start p) (width p)) -> GprOpIqPacket.same u v.
Proof.
 intro M. split;[exact (M Op)|]. split;[|exact (conj (M Enable) (M Tag))].
 exact (join u v 107 7 6 ltac:(lia) ltac:(lia) ltac:(lia) (M F7)
   (join u v 114 3 3 ltac:(lia) ltac:(lia) ltac:(lia) (M F3)
    (join u v 117 1 2 ltac:(lia) ltac:(lia) ltac:(lia) (M WordOp)
     (join u v 118 1 1 ltac:(lia) ltac:(lia) ltac:(lia) (M Imm) (M SrcPc))))).
Qed.
Lemma metadata st a p : let z:=contents st (merged_bus a) in
 cut z (start p) (width p)=cut (word st (id (source a))) (start p) (width p).
Proof.
 intros z. unfold z,merged_bus. cbn [contents width_of_tree].
 change (cut (parts (cut (word st (id (source a))) 70 95)
   (parts (word st (id (flags32 a))) (cut (word st (id (source a))) 0 38) 32 38) 95 70)
   (start p) (width p)=cut (word st (id (source a))) (start p) (width p)).
 unfold cut at 1. rewrite StqWrite.cut_split by (destruct p;cbn [start width];lia).
 destruct p;cbn [start width].
 - change (StqWrite.cut (parts (word st (id (flags32 a))) (cut (word st (id (source a))) 0 38) 32 38) 0 5=cut (word st (id (source a))) 0 5).
   rewrite StqWrite.cut_split by lia. exact (nested (word st (id (source a))) 0 38 0 5 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 - exact (nested (word st (id (source a))) 70 95 37 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 - exact (nested (word st (id (source a))) 70 95 44 3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 - exact (nested (word st (id (source a))) 70 95 47 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 - exact (nested (word st (id (source a))) 70 95 48 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 - exact (nested (word st (id (source a))) 70 95 49 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 - exact (nested (word st (id (source a))) 70 95 56 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 - exact (nested (word st (id (source a))) 70 95 88 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.
Theorem step init env s j i :
 DutTrace.legal init env s (S j) -> (i<64)%nat ->
 let st:=fst (s j) in flag st PhysicalGuard.running=true ->
 GprOpIqPacket.same (held (fst (s (S j))) i)
  (if active st i then word st (id (fresh i)) else held st i).
Proof.
 intros L I st R.
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H B]].
 pose proof (proj2 (Retire.reset_path _ _ _ H B)) as Z. fold st in Z.
 unfold flag,word in R. rewrite Z in R.
 destruct (MatchDecodeBus.powered _) eqn:E;[|discriminate].
 destruct (DutEdge.at_edge _ _ _ _ L) as [e [J U]].
 destruct (verified _ I) as (T & W & D & F & V).
 pose proof (MatchDecodeBus.mask d st _ _ _ 165 _ _ _ H B F ltac:(lia)
   (evaluate _ _ _ H V)) as A.
 destruct (fields _ I) as [Good Width].
 pose proof (evaluate _ _ _ H Good) as Old. rewrite Width in Old.
 pose proof (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux d st H _ _ _ 165 _ _ _ _ _ _ D ltac:(lia)
   (tap_bit _ _ H _ _ _ T) (PhysicalPc.get d st H _ _ _ _ W) Old)) as M.
 apply zipper. intro p. rewrite (sampled _ _ _ _ _ J U I). fold st.
 rewrite A. pose proof (metadata st (cell i) p) as Y. rewrite M in Y. exact Y.
Qed.
End GprIqEdge.
