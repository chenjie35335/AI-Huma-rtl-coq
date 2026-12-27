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
From Huma Require Import HumaDutGprPositivePins HumaDutReadRoute.
Module CsrPathIqAmoKind.
Import StqFastTypeTree StqFastTypeGate.
Definition math c := c=47.
Definition allowed v := (v=?0) || (v=?18).
Lemma union x y : allowed x=true -> allowed y=true -> allowed (Z.lor x y)=true.
Proof.
 unfold allowed. rewrite !orb_true_iff,!Z.eqb_eq.
 intros [->| ->] [->| ->];
  vm_compute;tauto.
Qed.
Fixpoint disabled g :=
 match g with
 | Loose _=>false | Off _ _=>true
 | Compare _ c=>negb (c=?47)
 | Gate _ a _=>disabled a
 end.
Fixpoint checked v :=
 match v with
 | Blank _ _=>true
 | Mask _ c g=>allowed (upper (c mod 2^22)) || disabled g
 | Union _ a b=>checked a && checked b
 end.
Fixpoint member v p :=
 match v with
 | Blank _ _=>false
 | Mask _ c g=>(upper (c mod 2^22)=?18) && (id (pin g)=?p)
 | Union _ a b=>member a p || member b p
 end.
Lemma pins i : (i<8)%nat -> let v:=bits (StqFastTypePins.port i) in checked v=true /\ member v (id (GprPositivePins.first (GprPositivePins.port i)))=true.
Proof. do 8 (destruct i;[split;reflexivity|]);lia. Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Variable q:link.
Hypothesis Q:atwidth q 43.
Local Notation B := (PhysicalGuard.read d st).
Lemma control_math g : control (row_at cells) q g ->
  exists b, B (id (pin g)) b /\
  (math (code st q) -> disabled g=true -> b=false).
Proof.
 induction g as [l|l r|l c|l a A r];cbn [control disabled pin].
 - intro T. exists (flag st (id l)). split;[exact (tap_bit _ _ H _ _ _ T)|intros;discriminate].
 - intros [R D]. exists false. split;[|auto].
   exact (TrapLogic.band _ _ H _ _ _ _ _ false _ D eq_refl (tap_bit _ _ H _ _ _ R)).
 - intros [C D]. exists (code st q =? c). split.
   2:{ intros U N. apply Z.eqb_neq. intro E. rewrite <- E in N.
       unfold math in U;rewrite U in N;discriminate. }
   rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in C.
   assert (P:proper 7 (t q 43 11)) by (split;[exact Q|cbn [t offset size];lia]).
   destruct (good_tap d st H 7 _ ltac:(lia) P) as [V E].
   apply (compute _ _ H _ _ _ _ _ _ D). unfold ev,test,RV.resize,RV.cast. cbn [evalExpr sfbits].
   unfold ev in E. rewrite E.
   change (value 1 (Z.land ((Z.b2z ((code st q mod 2^7) =? (c mod 2^7)) mod 2) mod 2) 1)
           = value 1 (Z.b2z (code st q =? c))).
   fold (code st q) in V. rewrite (Z.mod_small _ _ V), (Z.mod_small c (2^7) ltac:(lia)).
   destruct (code st q =? c);reflexivity.
 - intros (K & T & R & D). destruct (A T) as (a0 & X & Y).
   destruct (good_tap d st H 1 r ltac:(lia) R) as [V E].
   destruct (bool1 _ V) as [b F]. rewrite F in E.
   exists (a0 && b). split;[exact (TrapLogic.band _ _ H _ _ _ _ _ _ _ D X E)|].
   intros U N. now rewrite (Y U N).
Qed.
Variable p:Z.
Hypothesis Class:math (code st q).
Hypothesis On:flag st p=true.
Definition result v :=
 exists z, good d st 22 (op (root v)) z /\
 (math (code st q) -> allowed (upper z)=true) /\ (member v p=true -> upper z=18).
Lemma masked l c g :
 allowed (upper (c mod 2^22)) || disabled g=true ->
 control (row_at cells) q g ->
 drives l 22 (band (RV.lit 22 c) (spread (op (pin g)))) -> result (Mask l c g).
Proof.
 intros R T D. destruct (control_math _ T) as (b & A & F).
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
  - split.
    2:{ cbn [member]. rewrite andb_true_iff,!Z.eqb_eq. intros [M N].
        rewrite <-N,(ReadRoute.bit_value _ _ _ _ A) in On. rewrite On. exact M. }
    intro M. apply orb_true_iff in R as [V|V].
    + destruct b;[exact V|reflexivity].
    + rewrite (F M V). reflexivity.
Qed.
Lemma vector v : tree (row_at cells) q v -> checked v=true -> result v.
Proof.
 induction v as [l c|l c g|l a A b D];cbn [tree root].
 - intros T _. exists 0. split;[|split;[intros;reflexivity|discriminate]]. split;[lia|].
   apply (compute _ _ H _ _ _ _ _ _ T).
   apply Pack.resize_same;[lia|lia|]. unfold ev,band. cbn [evalExpr].
   change (value 22 (Z.land (c mod 2^22 mod 2^22) 0)=value 22 0). now rewrite Z.land_0_r.
 - intros (_ & _ & T & X) R. exact (masked _ _ _ R T X).
 - intros [X [Y T]] N. apply andb_true_iff in N as [E L]. destruct (A X E) as (x & [P U] & F). destruct (D Y L) as (y & [R V] & J).
    exists (Z.lor x y mod 2^22). split.
    + split;[apply Z.mod_pos_bound;lia|].
      apply (compute _ _ H _ _ _ _ _ _ T).
      unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in U,V. rewrite U,V.
      change (value 22 (Z.land (Z.lor (x mod 2^22 mod 2^22) (y mod 2^22 mod 2^22) mod 2^22 mod 2^22) (Z.ones 22))=
        value 22 (Z.lor x y mod 2^22)).
      now rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ P),(Z.mod_small _ _ R) by lia.
    + rewrite <- Z.land_ones,Z.land_lor_distr_l,!Z.land_ones,
        (Z.mod_small x _ P),(Z.mod_small y _ R) by lia.
      unfold upper. rewrite Z.shiftr_lor. destruct F as [F G]. destruct J as [J K].
      split;[intro M;exact (union _ _ (F M) (J M))|].
      cbn [member]. intro R0. apply orb_true_iff in R0 as [R0|R0].
      * specialize (G R0). unfold upper in G. rewrite G. specialize (J Class).
        unfold allowed,upper in J. rewrite orb_true_iff,!Z.eqb_eq in J. destruct J as [->| ->];reflexivity.
      * specialize (K R0). unfold upper in K. rewrite K. specialize (F Class).
        unfold allowed,upper in F. rewrite orb_true_iff,!Z.eqb_eq in F. destruct F as [->| ->];reflexivity.
Qed.
End Circuit.
End CsrPathIqAmoKind.
