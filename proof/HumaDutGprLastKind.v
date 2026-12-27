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
From Huma Require Import HumaDutGprPermitTree HumaDutGprPermitPins HumaDutGprPositivePins HumaDutGprPositiveMask HumaDutGprPositiveOp.
Module GprLastKind.
Import StqFastTypeTree StqFastTypeGate GprPositivePins.
Definition admissible b v := if b:bool then (v=?0)||(v=?16)||(v=?17) else (v=?0)||(v=?3).
Definition mute r b k := if b:bool then k=?id (alu r) else (k=?id (mul r)) || (k=?id (divsel r)).
Definition off d st r b := forall k, mute r b k=true -> PhysicalGuard.read d st k false.
Lemma modes d st i : observed d st -> (i<8)%nat -> exists b, off d st (port i) b.
Proof.
  intros H I. pose proof (proj1 (wires _ I)) as T. pose proof (proj1 (GprPermitPins.each _ I)) as Q.
  unfold route in T. cbv zeta in T. rewrite !andb_true_iff in T.
  destruct T as [[[[[[[[[[[S R] O] E] N] A] M] U] D] F] G] J].
  pose proof (GprPositiveOp.opcode _ _ H _ Q _ _ R ltac:(lia)) as X.
  pose proof (GprPositiveOp.piece_value _ _ H _ Q 36 7 ltac:(lia) ltac:(lia) ltac:(lia)) as V.
  pose proof (GprPositiveOp.different _ _ H _ _ _ O V) as C.
  pose proof (GprPositiveOp.cmp _ _ H _ _ _ _ E V ltac:(lia)) as Y.
  destruct (_ =? 1) eqn:K7.
  - exists true. intros k Z. apply Z.eqb_eq in Z. subst k.
    pose proof (GprPositiveOp.pair_ok _ _ H _ _ _ _ _ A X C) as B. now rewrite andb_false_r in B.
  - exists false. intros k Z.
    pose proof (GprPositiveOp.pair_ok _ _ H _ _ _ _ _ M X Y) as P. rewrite andb_false_r in P.
    destruct (GprPositiveOp.piece_value _ _ H _ Q 25 1 ltac:(lia) ltac:(lia) ltac:(lia)) as [Z0 L].
    destruct (bool1 _ Z0) as [b B]. rewrite B in L.
    change ((k=?id (mul (port i))) || (k=?id (divsel (port i)))=true) in Z.
    rewrite orb_true_iff,!Z.eqb_eq in Z. destruct Z as [->| ->].
    + exact (GprPositiveOp.pair_ok _ _ H _ _ _ _ _ U P (GprPositiveOp.inv _ _ H _ _ b N L)).
    + exact (TrapLogic.band d st H _ _ _ _ _ false b (GprPositiveMask.extract _ _ _ _ D) P L).
Qed.
Definition math c := c=51.
Section Mode.
Variable pinrow:GprPositivePins.row.
Variable md:bool.
Local Notation allowed := (admissible md).
Lemma union x y : allowed x=true -> allowed y=true -> allowed (Z.lor x y)=true.
Proof.
 destruct md;unfold admissible;rewrite !orb_true_iff,!Z.eqb_eq;
   [intros [[->| ->]| ->] [[->| ->]| ->]|intros [->| ->] [->| ->]];vm_compute;tauto.
Qed.
Fixpoint disabled g :=
 match g with
 | Loose _=>false | Off _ _=>true
 | Compare _ c=>negb (c=?51)
 | Gate _ a _=>disabled a
 end.
Fixpoint checked v :=
 match v with
 | Blank _ _=>true
 | Mask _ c g=>allowed (upper (c mod 2^22)) || (disabled g || mute pinrow md (id (pin g)))
 | Union _ a b=>checked a && checked b
 end.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Hypothesis Koff:off d st pinrow md.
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
Definition result v :=
 exists z, good d st 22 (op (root v)) z /\
 (math (code st q) -> allowed (upper z)=true).
Lemma masked l c g :
 allowed (upper (c mod 2^22)) || (disabled g || mute pinrow md (id (pin g)))=true ->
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
  - intro M. apply orb_true_iff in R as [V|V].
    + destruct b;[exact V|destruct md;reflexivity].
    + apply orb_true_iff in V as [V|V];[rewrite (F M V);destruct md;reflexivity|].
      pose proof (Koff _ V) as K. unfold PhysicalGuard.read in A,K. rewrite K in A.
      destruct b;[discriminate|destruct md;reflexivity].
Qed.
Lemma vector v : tree (row_at cells) q v -> checked v=true -> result v.
Proof.
 induction v as [l c|l c g|l a A b D];cbn [tree root].
 - intros T _. exists 0. split;[|intros;destruct md;reflexivity]. split;[lia|].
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
      unfold upper. rewrite Z.shiftr_lor. intro M. exact (union _ _ (F M) (J M)).
Qed.
End Circuit.
End Mode.
Lemma pins i b : (i<8)%nat -> checked (port i) b (bits (StqFastTypePins.port i))=true.
Proof. do 8 (destruct i;[destruct b;vm_compute;reflexivity|]);lia. Qed.
End GprLastKind.
