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
Module GprPositiveMask.
Import WbRobMask.
Definition spread7 e :=
 let two:=join 2 1 e e in let four:=join 4 2 two two in join 7 4 (join 3 2 e two) four.
Definition check_g (f:lookup_fn) g :=
 match g with
 | Loose l => shape_b f l 1
 | Off l r => shape_b f r 1 && drives_b f l 1 (band (RV.lit 1 0) (op r))
 | _=>false end.
Fixpoint certify f v :=
 match v with
 | Blank l c => drives_b f l 7 (band (RV.lit 7 c) (RV.lit 7 0))
 | Mask l c g => (negb (Z.testbit c 6) || sealed g) && check_g f g &&
     drives_b f l 7 (band (RV.lit 7 c) (spread7 (op (pin g))))
 | Union l a b => certify f a && certify f b && drives_b f l 7 (VExprBinOp VBinBOr (op (root a)) (op (root b)))
 end.
Lemma extract ps l w e : drives_b (cache ps) l w e=true -> drives l w e.
Proof. intro T. apply drives_ok in T. unfold eqn_at in T. now rewrite cache_ok in T. Qed.
Lemma width ps l w : shape_b (cache ps) l w=true -> atwidth l w.
Proof. intro T. apply shape_ok in T. unfold shape in T. now rewrite cache_ok in T. Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma low ps g : check_g (cache ps) g=true ->
  exists b, B (id (pin g)) b /\ (sealed g=true -> b=false).
Proof.
  destruct g as [l|l r| | ];cbn [pin check_g sealed];try discriminate.
  - intro T. exists (flag st (id l)). split;[exact (tap_bit _ _ H _ _ _ (width _ _ _ T))|discriminate].
  - rewrite andb_true_iff. intros [R D]. exists false. split;[|auto].
    exact (TrapLogic.band _ _ H _ _ _ _ _ false _ (extract _ _ _ _ D) eq_refl (tap_bit _ _ H _ _ _ (width _ _ _ R))).
Qed.
Definition clear l := exists z, good d st 7 (op l) z /\ Z.testbit z 6=false.
Lemma masked ps l c g : (negb (Z.testbit c 6) || sealed g)=true ->
  check_g (cache ps) g=true ->
  drives l 7 (band (RV.lit 7 c) (spread7 (op (pin g)))) -> clear l.
Proof.
  intros R T D. destruct (low _ _ T) as [b [A F]].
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
  - destruct b;[|reflexivity]. rewrite Z.mod_pow2_bits_low by lia.
    destruct (Z.testbit c 6);[discriminate (F R)|reflexivity].
Qed.
Lemma vector ps v : certify (cache ps) v=true -> clear (root v).
Proof.
  induction v as [l c|l c g|l a A b D];cbn [certify root].
  - intro T. exists 0. split;[|reflexivity]. split;[lia|].
    apply (compute _ _ H _ _ _ _ _ _ (extract _ _ _ _ T)).
    apply Pack.resize_same;[lia|lia|]. unfold ev,band. cbn [evalExpr].
    change (value 7 (Z.land (c mod 2^7 mod 2^7) 0)=value 7 0). now rewrite Z.land_0_r.
  - rewrite !andb_true_iff. intros [[R T] X]. exact (masked _ _ _ _ R T (extract _ _ _ _ X)).
  - rewrite !andb_true_iff. intros [[X Y] T]. destruct (A X) as [x [[P U] F]]. destruct (D Y) as [y [[R V] J]].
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
End GprPositiveMask.
