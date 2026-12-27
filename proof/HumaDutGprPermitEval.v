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
From Huma Require Import HumaDutReclaim.
Module GprPermitEval.
Import GprPermitTree.
Definition excluded x := x=35 \/ x=99.
Definition code st q := pick st 7 (t q 43 11).
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Variable q:link.
Hypothesis Q:atwidth q 43.
Hypothesis N:excluded (code st q).
Local Notation B := (PhysicalGuard.read d st).
Lemma low g : control (row_at cells) q g ->
  exists b, B (id (pin g)) b /\ (sealed g=true -> b=false).
Proof.
  induction g as [l|l r|l c|l a A r];cbn [control sealed pin].
  - intro T. exists (flag st (id l)). split;[exact (tap_bit _ _ H _ _ _ T)|discriminate].
  - intros [R D]. exists false. split;[|auto].
    exact (TrapLogic.band _ _ H _ _ _ _ _ false _ D eq_refl (tap_bit _ _ H _ _ _ R)).
  - intros [C D]. exists false. split;[|auto].
    rewrite !andb_true_iff, !negb_true_iff,!Z.eqb_neq,Z.leb_le,Z.ltb_lt in C.
    assert (P:proper 7 (t q 43 11)) by (split;[exact Q|cbn [t offset size];lia]).
    destruct (good_tap d st H 7 _ ltac:(lia) P) as [V E].
    apply (compute _ _ H _ _ _ _ _ _ D). unfold ev,test,RV.resize,RV.cast. cbn [evalExpr sfbits].
    unfold ev in E. rewrite E.
    change (value 1 (Z.land ((Z.b2z ((code st q mod 2^7) =? (c mod 2^7)) mod 2) mod 2) 1)=value 1 0).
    fold (code st q) in V. unfold excluded in N.
    rewrite (Z.mod_small _ _ V), (Z.mod_small c (2^7) ltac:(lia)),(proj2 (Z.eqb_neq (code st q) c) ltac:(lia)). reflexivity.
  - intros [T [R D]]. destruct (A T) as [a0 [X Y]].
    destruct (good_tap d st H 1 r ltac:(lia) R) as [V E].
    destruct (bool1 _ V) as [b F]. rewrite F in E.
    exists (a0 && b). split;[exact (TrapLogic.band _ _ H _ _ _ _ _ _ _ D X E)|].
    intro S. now rewrite (Y S).
Qed.
Definition clear l := exists z, good d st 22 (op l) z /\ Z.testbit z 16=false.
Lemma masked l c g : (negb (Z.testbit c 16) || sealed g)=true ->
  control (row_at cells) q g ->
  drives l 22 (band (RV.lit 22 c) (spread (op (pin g)))) -> clear l.
Proof.
  intros R T D. destruct (low _ T) as [b [A F]].
  assert (E:ev d st (spread (op (pin g))) = value 22 (if b then Z.ones 22 else 0)).
  { unfold ev,spread,op,node,join,RV.cast. cbn [evalExpr sfbits].
    unfold PhysicalGuard.read in A. rewrite A. destruct b;reflexivity. }
  exists (if b then c mod 2^22 else 0). split.
  - split;[destruct b;[apply Z.mod_pos_bound;lia|lia]|].
    apply (compute _ _ H _ _ _ _ _ _ D).
    apply Pack.resize_same;[lia|destruct b;[apply Z.mod_pos_bound;lia|lia]|].
    unfold ev,band. cbn [evalExpr]. unfold ev in E. rewrite E.
    destruct b.
    + change (value 22 (Z.land (c mod 2^22 mod 2^22) (Z.ones 22))=value 22 (c mod 2^22)).
      rewrite Z.land_ones,!Z.mod_mod by lia. reflexivity.
    + change (value 22 (Z.land (c mod 2^22 mod 2^22) 0)=value 22 0). now rewrite Z.land_0_r.
  - destruct b;[|reflexivity]. rewrite Z.mod_pow2_bits_low by lia.
    destruct (Z.testbit c 16);[discriminate (F R)|reflexivity].
Qed.
Lemma vector v : tree (row_at cells) q v -> clear (root v).
Proof.
  induction v as [l c|l c g|l a A b D];cbn [tree root].
  - intro T. exists 0. split;[|reflexivity]. split;[lia|].
    apply (compute _ _ H _ _ _ _ _ _ T).
    apply Pack.resize_same;[lia|lia|]. unfold ev,band. cbn [evalExpr].
    change (value 22 (Z.land (c mod 2^22 mod 2^22) 0)=value 22 0). now rewrite Z.land_0_r.
  - intros [R [T X]]. exact (masked _ _ _ R T X).
  - intros [X [Y T]]. destruct (A X) as [x [[P U] F]]. destruct (D Y) as [y [[R V] J]].
    exists (Z.lor x y mod 2^22). split.
    + split;[apply Z.mod_pos_bound;lia|].
      apply (compute _ _ H _ _ _ _ _ _ T).
      unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in U,V. rewrite U,V.
      change (value 22 (Z.land (Z.lor (x mod 2^22 mod 2^22) (y mod 2^22 mod 2^22) mod 2^22 mod 2^22) (Z.ones 22))=
        value 22 (Z.lor x y mod 2^22)).
      now rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ P),(Z.mod_small _ _ R) by lia.
    + rewrite Z.mod_pow2_bits_low,Z.lor_spec,F,J by lia. reflexivity.
Qed.
End Circuit.
Theorem decode d st x : observed d st -> checked (row_at cells) x -> excluded (code st (queue x)) ->
  word st (id (permit x))=0.
Proof.
  intros H [Q [V [R [T [A D]]]]] N.
  destruct (vector _ _ H _ Q N _ T) as [z [P F]].
  pose proof (MatchFtqBus.same _ _ _ _ _ P) as E.
  assert (U:atwidth (root (bits x)) 22).
  { destruct (bits x);cbn [tree root] in T |- *;
    [|destruct T as [_ [_ T]]|destruct T as [_ [_ T]]];exact (width_of _ _ _ T). }
  pose proof (good_tap d st H 1 (t (root (bits x)) 22 16) ltac:(lia)
    ltac:(split;[exact U|cbn [t offset size];lia])) as [L G].
  rewrite <- Reclaim.extract in F by lia. rewrite <- E in F.
  change ((pick st 1 (t (root (bits x)) 22 16) =? 1)=false) in F.
  destruct (bool1 _ L) as [b K]. rewrite K in F,G. destruct b;[discriminate|].
  pose proof (TrapLogic.band d st H _ _ _ _ _ false _ A G (tap_bit d st H _ _ _ R)) as M.
  pose proof (TrapLogic.band d st H _ _ _ _ _ false _ D M (tap_bit d st H _ _ _ V)) as W.
  unfold word. rewrite (proj2 (PhysicalGuard.field _ _ _ _ W)). reflexivity.
Qed.
End GprPermitEval.
