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
From Huma Require Import HumaDutGprPositiveReplay HumaDutSpecMap.
From Huma Require Import HumaDutSpecZero HumaDutStateNextInput HumaDutStateNextFresh.
Module CsrPathOldBound.
Import SpecZero.
Import GprPositiveFlow GprPositiveOp MatchPipe MatchDecodeBus MatchExtract GprPositiveFields GprPositivePins.
Module En:=GprPermitFlow.
Definition safe a f b:=b=1 -> f=0 -> a<33.
Lemma raw_ok d st i:observed d st -> (i<8)%nat ->
 safe (slice st (single (raw Rd i)) 6) (slice st (single (raw Fp i)) 1)
      (slice st (single (En.raw i)) 1).
Proof.
 intros H I. destruct (GprPermit.ids _ I) as [_ P].
 destruct (GprPositivePins.wires _ I) as [_ A].
 pose proof (GprPositivePins.mux _ I) as D.
 pose proof (GprPermitPins.each _ I) as (Q & V & _ & T & K & J).
 set (x:=GprPermitPins.port i) in *. set (r:=GprPositivePins.port i) in *.
 unfold field in A. cbv zeta in A. rewrite !andb_true_iff in A.
 destruct A as [[[[[[[[[[[[_ _] _] _] _] _] _] SW] AD] NZ] U] SP] FP].
 pose proof (tap_bit d st H _ _ _ (width_of _ _ _ (GprPositiveMask.extract _ _ _ _ SW))) as Ctrl.
 set (q:=GprPermitTree.queue x).
 destruct (GprPositiveOp.piece_value _ _ H q Q 18 5 ltac:(lia) ltac:(lia) ltac:(lia)) as [Y P0].
 fold (rd5 st q) in Y,P0.
 assert (Good:good d st 6 (extend q) (rd5 st q)).
 { split;[lia|]. pose proof (join_value d st 1 5 (RV.lit 1 0) _ 0 _ ltac:(lia) ltac:(lia) eq_refl P0) as L0.
   unfold parts in L0. rewrite Zmod_0_l,Z.shiftl_0_l,Z.lor_0_l,(Z.mod_small _ _ Y) in L0 by lia. exact L0. }
 assert (Lit:good d st 6 (RV.lit 6 32) 32) by (split;[lia|reflexivity]).
 pose proof (LoadLogic.mux d st H _ _ _ _ _ _ _ _ _ _ D ltac:(lia) Ctrl Lit Good) as Index.
 pose proof (GprPositiveBit.tap d st H _ _ 16 _ (GprPositiveBit.width _ _ T)
   ltac:(lia) ltac:(lia) eq_refl) as B.
 pose proof (tap_bit d st H _ _ _ V) as Val.
 pose proof (tap_bit d st H _ _ _ (width_of _ _ _ (GprPositiveMask.extract _ _ _ _ U))) as Nonzero.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ K B Nonzero) as Mid.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ J Mid Val) as Last.
 unfold safe. intro Permit. intros _.
 change (cut (word st (En.raw i)) 0 1=1) in Permit.
 change (cut (word st (id (addr r))) 0 6<33).
 rewrite <-P in Permit. unfold cut in *. rewrite StqWrite.cut_zero,(SpecZero.one _ _ _ _ Last) in Permit by lia.
 assert (On:flag st (id (GprPermitTree.valid x))=true).
 { destruct (flag st (id (GprPermitTree.valid x))) eqn:F;[reflexivity|].
   rewrite andb_false_r in Permit. discriminate. }
 rewrite On in Val. rewrite StqWrite.cut_zero,(enabled _ _ H _ _ _ _ AD Index Val),(Z.mod_small _ _ (proj1 Index)) by lia.
 destruct (flag _ _);lia.
Qed.
Lemma decoded start env s j i:DutTrace.legal start env s (S j) -> (i<8)%nat ->
 let st:=fst (s (S j)) in safe (db Rd st i) (db Fp st i) (En.db st i).
Proof.
 induction j as [|j IH];intros L I;cbv zeta;
   rewrite (latchD _ _ _ _ _ Rd L I),(latchD _ _ _ _ _ Fp L I),(En.latchD _ _ _ _ _ L I).
 - rewrite (GprPermit.reset0 _ _ _ _ L). intro E. discriminate E.
 - destruct (powered _);[|intro E;discriminate E]. pose proof (DutEdge.previous _ _ _ _ L) as P.
   destruct (take_decode _);[|exact (IH P I)].
   destruct (Frame.at_edge _ _ _ _ P) as [d H]. exact (raw_ok _ _ _ H I).
Qed.
End CsrPathOldBound.
