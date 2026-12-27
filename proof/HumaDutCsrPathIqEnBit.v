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
From Huma Require Import HumaDutGprPositiveBit HumaDutNpcDeepSrcFlow HumaDutCsrPathMark.
Module CsrPathIqEnBit.
Import GprPositivePins GprPositiveBit.
Fixpoint enabled v j :=
 match v with
 | Mask _ c g => Z.testbit c 15 && (id (pin g) =? j)
 | Union _ a b => enabled a j || enabled b j
 | _=>false end.
Lemma marked i:(i<8)%nat -> enabled (bits (GprPermitPins.port i)) (id (fst(CsrPathMark.mark i)))=true.
Proof. intro I. do 8 (destruct i;[vm_compute;reflexivity|]);lia. Qed.
Lemma circuit i:(i<8)%nat -> let x:=GprPermitPins.port i in
 drives (NpcDeepSrcFlow.pin i) 1 (band (tap_expr 1 (t (root (bits x)) 22 15)) (op (valid x))).
Proof. intro I. do 8 (destruct i;[vm_compute;reflexivity|]);lia. Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma set q v j : tree (row_at cells) q v -> enabled v j=true -> B j true ->
    Z.testbit (word st (id (root v))) 15=true.
Proof.
  induction v as [l c|l c g|l a A b D];cbn [enabled tree root].
  - discriminate.
  - intros [_ [_ T]] M R. rewrite andb_true_iff,Z.eqb_eq in M. destruct M as [F <-].
    assert (E:ev d st (spread (op (pin g))) = value 22 (Z.ones 22)).
    { unfold ev,spread,op,node,join,RV.cast. cbn [evalExpr sfbits].
      unfold PhysicalGuard.read in R. now rewrite R. }
    assert (G:good d st 22 (op l) (c mod 2^22)).
    { split;[apply Z.mod_pos_bound;lia|]. apply (compute _ _ H _ _ _ _ _ _ T).
      apply Pack.resize_same;[lia|apply Z.mod_pos_bound;lia|].
      unfold ev,band. cbn [evalExpr]. unfold ev in E. rewrite E.
      change (value 22 (Z.land (c mod 2^22 mod 2^22) (Z.ones 22))=value 22 (c mod 2^22)).
      rewrite Z.land_ones,!Z.mod_mod by lia. reflexivity. }
    rewrite (MatchFtqBus.same _ _ _ _ _ G),Z.mod_pow2_bits_low by lia. exact F.
  - intros [X [Y T]] M J.
    destruct (PhysicalPc.get d st H _ _ _ _ (width _ _ X)) as [P U].
    destruct (PhysicalPc.get d st H _ _ _ _ (width _ _ Y)) as [R V].
    set (x:=word st (id (root a))) in *. set (y:=word st (id (root b))) in *.
    assert (G:good d st 22 (op l) (Z.lor x y mod 2^22)).
    { split;[apply Z.mod_pos_bound;lia|]. apply (compute _ _ H _ _ _ _ _ _ T).
      unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in U,V. rewrite U,V.
      change (value 22 (Z.land (Z.lor (x mod 2^22 mod 2^22) (y mod 2^22 mod 2^22) mod 2^22 mod 2^22) (Z.ones 22))=
        value 22 (Z.lor x y mod 2^22)).
      now rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ P),(Z.mod_small _ _ R) by lia. }
    rewrite (MatchFtqBus.same _ _ _ _ _ G),Z.mod_pow2_bits_low,Z.lor_spec by lia.
    apply orb_true_iff. apply orb_true_iff in M as [M|M];[left;exact (A X M J)|right;exact (D Y M J)].
Qed.
End Circuit.
End CsrPathIqEnBit.
