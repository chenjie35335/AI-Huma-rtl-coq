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
From Huma Require Import HumaDutStqFastTypeTree HumaDutStqFastTypeGate.
From Huma Require Import HumaDutStqFastTypePins.

From Huma Require Import HumaDutNpcDeepVector.
From Huma Require Import HumaDutGprLastImmPins.
From Huma Require Import HumaDutCsrPathClass HumaDutCsrPathMark.
Module PipelineTrapBackVector.
Import StqFastTypeTree StqFastTypeGate NpcDeepVector.
Section Reverse.
Variable brk:bool.
Variable gate_id:Z.
Definition allowed k z :=
 if k=?15 then negb (Z.testbit z (if brk then 18 else 17)) || Z.testbit z 19
 else negb (Z.testbit z 20) || Z.testbit z (if brk then 17 else 18) || Z.testbit z 19 || Z.testbit z 21.
Lemma closed k x y:allowed k x=true -> allowed k y=true -> allowed k (Z.lor x y)=true.
Proof.
 unfold allowed. destruct (k=?15);rewrite !Z.lor_spec,negb_orb,?orb_true_iff,?andb_true_iff;tauto.
Qed.
Lemma zero k:allowed k 0=true.
Proof. unfold allowed. destruct (k=?15),brk;reflexivity. Qed.
Lemma exclude k z:allowed k z=true -> upper z<>(if brk then 10 else 9).
Proof.
 intros A E.
 assert (U:forall j,0<=j -> Z.testbit z (j+17)=Z.testbit (if brk then 10 else 9) j).
 { intros j J. rewrite <-E. unfold upper. now rewrite Z.shiftr_spec by lia. }
 unfold allowed in A. destruct brk,(k=?15);
   try change 21 with (4+17) in A;try change 20 with (3+17) in A;
   try change 19 with (2+17) in A;try change 18 with (1+17) in A;
   try change 17 with (0+17) in A;
   repeat rewrite U in A by lia;discriminate.
Qed.
Fixpoint check k v:=
 match v with
 | Blank _ _=>true
 | Mask _ c g=>allowed k (c mod 2^22) || (known g k && negb (eligible g k)) || (id (pin g)=?gate_id)
 | Union _ a b=>check k a && check k b end.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Hypothesis Off:PhysicalGuard.read d st gate_id false.
Variable q:link.
Hypothesis Q:atwidth q 43.
Definition result v := exists z, good d st 22 (op (root v)) z /\
 (check (code st q) v=true -> allowed (code st q) z=true).
Lemma masked l c g : control (row_at cells) q g ->
 drives l 22 (band (RV.lit 22 c) (spread (op (pin g)))) -> result (Mask l c g).
Proof.
 intros T D. destruct (NpcDeepVector.gate _ _ H _ Q _ T) as (b & A & F).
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

  - cbn [check]. rewrite !orb_true_iff,!andb_true_iff,!negb_true_iff.
    destruct b;[|intros;apply zero]. intros [[Y|[J L]]|Z];[exact Y|specialize (F J);congruence|]. apply Z.eqb_eq in Z. rewrite Z in A. unfold PhysicalGuard.read in Off,A. rewrite Off in A. discriminate.
Qed.
Lemma vector v : tree (row_at cells) q v -> result v.
Proof.
 induction v as [l c|l c g|l a A b D];cbn [tree root].
 - intro T. exists 0. split;[|intros;apply zero]. split;[lia|].
   apply (compute _ _ H _ _ _ _ _ _ T).
   apply Pack.resize_same;[lia|lia|]. unfold ev,band. cbn [evalExpr].
   change (value 22 (Z.land (c mod 2^22 mod 2^22) 0)=value 22 0). now rewrite Z.land_0_r.
 - intros (_ & _ & T & X). exact (masked _ _ _ T X).
 - intros [X [Y T]]. destruct (A X) as (x & [P U] & F). destruct (D Y) as (y & [R V] & J).
    exists (Z.lor x y mod 2^22). split.
    + split;[apply Z.mod_pos_bound;lia|].
      apply (compute _ _ H _ _ _ _ _ _ T).
      unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in U,V. rewrite U,V.
      change (value 22 (Z.land (Z.lor (x mod 2^22 mod 2^22) (y mod 2^22 mod 2^22) mod 2^22 mod 2^22) (Z.ones 22))=
        value 22 (Z.lor x y mod 2^22)).
      now rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ P),(Z.mod_small _ _ R) by lia.
    + rewrite <- Z.land_ones,Z.land_lor_distr_l,!Z.land_ones,
        (Z.mod_small x _ P),(Z.mod_small y _ R) by lia.

      cbn [check]. rewrite andb_true_iff. intros [E L].
      exact (closed _ _ _ (F E) (J L)).
Qed.
End Circuit.
End Reverse.
From Huma Require Import HumaDutPipelineSfencePins.
Import PipelineSfencePins.
Definition control_id br i:=id (if br:bool then b (pins i) else e (pins i)).
Lemma wires br i k:(i<8)%nat -> 0<=k<128 -> check br (control_id br i) k (bits (StqFastTypePins.port i))=true.
Proof.
 intros I K. assert (V:forallb (fun n=>check br (control_id br i) (Z.of_nat n) (bits (StqFastTypePins.port i))) (seq 0 128)=true)
 by (destruct br;do 8 (destruct i;[vm_compute;reflexivity|]);lia).
 apply forallb_forall with (x:=Z.to_nat k) in V;[|apply in_seq;lia].
 now rewrite Z2Nat.id in V by lia.
Qed.
End PipelineTrapBackVector.
