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
Module CsrPathVector.
Import StqFastTypeTree StqFastTypeGate NpcDeepVector.
Definition csr:=1036320.
(* At opcode SYSTEM, masks that may survive have either no observed bits,
   the CSR control vector, or a high class bit incompatible with type 7. *)
Definition allowed a:=(a=?0) || (a=?observe csr) || Z.testbit a 20 || Z.testbit a 21.
Lemma closed a b : allowed a=true -> allowed b=true -> allowed (Z.lor a b)=true.
Proof.
 unfold allowed. rewrite !Z.lor_spec,!orb_true_iff,!Z.eqb_eq.
 intros [[[->| ->]|A]|A] [[[->| ->]|B]|B];rewrite ?Z.lor_0_l,?Z.lor_0_r,?Z.lor_diag;tauto.
Qed.
Lemma implies z : allowed (observe z)=true -> upper z=7 -> observe z=observe csr.
Proof.
 unfold allowed. rewrite !orb_true_iff,!Z.eqb_eq. intro D. intro E. unfold upper in E.
 assert (X:Z.shiftr (observe z) 17=7) by (unfold observe;rewrite Z.shiftr_land,E;reflexivity).
 destruct D as [[[Z0|T]|Y]|Y].
 - rewrite Z0 in X. discriminate.
 - exact T.
 - apply (f_equal (fun y=>Z.testbit y 3)) in X. cbv beta in X. rewrite Z.shiftr_spec in X by lia.
   change (Z.testbit (observe z) 20=false) in X. congruence.
 - apply (f_equal (fun y=>Z.testbit y 4)) in X. cbv beta in X. rewrite Z.shiftr_spec in X by lia.
   change (Z.testbit (observe z) 21=false) in X. congruence.
Qed.
Fixpoint check v:=
 match v with
 | Blank _ _=>true
 | Mask _ c g=>allowed (observe (c mod 2^22)) || (known g 115 && negb (eligible g 115))
 | Union _ a b=>check a && check b end.
Lemma wires i : (i<8)%nat -> check (bits (StqFastTypePins.port i))=true.
Proof. intro I. do 8 (destruct i;[vm_compute;reflexivity|]);lia. Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Variable q:link.
Hypothesis Q:atwidth q 43.
Hypothesis K:code st q=115.
Definition result v := exists z, good d st 22 (op (root v)) z /\
 (check v=true -> allowed (observe z)=true).
Lemma masked l c g : control (row_at cells) q g ->
 drives l 22 (band (RV.lit 22 c) (spread (op (pin g)))) -> result (Mask l c g).
Proof.
 intros T D. destruct (gate d st H q Q _ T) as (b & A & F).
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

  - cbn [check]. rewrite orb_true_iff,andb_true_iff,negb_true_iff. rewrite K in F.
    intros [Y|[J L]];[destruct b;[exact Y|reflexivity]|rewrite (F J),L;reflexivity].
Qed.
Lemma vector v : tree (row_at cells) q v -> result v.
Proof.
 induction v as [l c|l c g|l a A b D];cbn [tree root].
 - intro T. exists 0. split;[|intros;reflexivity]. split;[lia|].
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
      unfold observe. rewrite Z.land_lor_distr_l. exact (closed _ _ (F E) (J L)).
Qed.
End Circuit.
End CsrPathVector.
