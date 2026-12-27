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
From Huma Require Import HumaDutGprPositiveMask HumaDutGprPositivePins.
Module CsrPathIqFpMask.
Import WbRobMask GprPositiveMask.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Variable bpos:Z.
Hypothesis B:0<=bpos<7.
Fixpoint safe v :=
 match v with
 | Blank _ _ => true
 | Mask _ c g => negb (Z.testbit c bpos) || sealed g
 | Union _ a b => safe a && safe b
 end.
Definition clear l := exists z, good d st 7 (op l) z /\ Z.testbit z bpos=false.
Lemma masked ps l c g : (negb (Z.testbit c bpos) || sealed g)=true ->
  check_g (cache ps) g=true ->
  drives l 7 (band (RV.lit 7 c) (spread7 (op (pin g)))) -> clear l.
Proof.
  intros R T D. destruct (low _ _ H _ _ T) as [b [A F]].
  assert (E:ev d st (spread7 (op (pin g))) = value 7 (if b then Z.ones 7 else 0)).
  { unfold ev,spread7,op,node,join,RV.cast. cbn [evalExpr sfbits].
    unfold PhysicalGuard.read in A. rewrite A. destruct b;reflexivity. }
  exists (if b then c mod 2^7 else 0). split.
  - split;[destruct b;[apply Z.mod_pos_bound;lia|lia]|].
    apply (compute _ _ H _ _ _ _ _ _ D).
    apply Pack.resize_same;[lia|destruct b;[apply Z.mod_pos_bound;lia|lia]|].
    unfold ev,band. cbn [evalExpr]. unfold ev in E. rewrite E.
    destruct b.
    + change (value 7 (Z.land (c mod 2^7 mod 2^7) (Z.ones 7))=value 7 (c mod 2^7)).
      rewrite Z.land_ones,!Z.mod_mod by lia. reflexivity.
    + change (value 7 (Z.land (c mod 2^7 mod 2^7) 0)=value 7 0). now rewrite Z.land_0_r.
  - destruct b;[|apply Z.testbit_0_l]. rewrite Z.mod_pow2_bits_low by lia.
    destruct (Z.testbit c bpos);[discriminate (F R)|reflexivity].
Qed.
Lemma vector ps v : certify (cache ps) v=true -> safe v=true -> clear (root v).
Proof.
  induction v as [l c|l c g|l a A b D];cbn [certify root safe].
  - intros T _. exists 0. split;[|apply Z.testbit_0_l]. split;[lia|].
    apply (compute _ _ H _ _ _ _ _ _ (extract _ _ _ _ T)).
    apply Pack.resize_same;[lia|lia|]. unfold ev,band. cbn [evalExpr].
    change (value 7 (Z.land (c mod 2^7 mod 2^7) 0)=value 7 0). now rewrite Z.land_0_r.
  - rewrite !andb_true_iff. intros [[_ T] X] R. exact (masked _ _ _ _ R T (extract _ _ _ _ X)).
  - rewrite !andb_true_iff. intros [[X Y] T] [P1 P2]. destruct (A X P1) as [x [[P U] F]]. destruct (D Y P2) as [y [[R V] J]].
    exists (Z.lor x y mod 2^7). split.
    + split;[apply Z.mod_pos_bound;lia|].
      apply (compute _ _ H _ _ _ _ _ _ (extract _ _ _ _ T)).
      unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in U,V. rewrite U,V.
      change (value 7 (Z.land (Z.lor (x mod 2^7 mod 2^7) (y mod 2^7 mod 2^7) mod 2^7 mod 2^7) (Z.ones 7))=
        value 7 (Z.lor x y mod 2^7)).
      now rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ P),(Z.mod_small _ _ R) by lia.
    + rewrite Z.mod_pow2_bits_low,Z.lor_spec,F,J by lia. reflexivity.
Qed.
End Circuit.
Fixpoint enrich v t:=
 match v,t with
 | Union l a b, Union _ x y => Union l (enrich a x) (enrich b y)
 | Mask l c _, Mask _ _ (Off x y) => Mask l c (Off x y)
 | _,_ => v
 end.
Definition enhanced i:=enrich (GprPositivePins.fp (GprPositivePins.port i)) (bits (GprPermitPins.port i)).
Lemma allowed i bpos: (i<8)%nat -> 4<=bpos<=5 -> safe bpos (enhanced i)=true.
Proof.
 intros I X. assert (R:bpos=4 \/ bpos=5) by lia. destruct R as [->| ->];do 8 (destruct i;[vm_compute;reflexivity|]);lia.
Qed.
Lemma certificate: (let f:=cache GprPositivePins.ps in forallb (fun i=>certify f (enhanced i)) (seq 0 8))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wired i:(i<8)%nat -> certify (cache GprPositivePins.ps) (enhanced i)=true.
Proof. intro I. exact (proj1 (forallb_forall _ _) certificate i ltac:(apply in_seq;lia)). Qed.
End CsrPathIqFpMask.
