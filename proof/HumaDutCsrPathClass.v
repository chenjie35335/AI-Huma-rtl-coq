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
Module CsrPathClass.
Import StqFastTypeTree StqFastTypeGate NpcDeepVector.
(* Outside the CSR decode at least one of the three low class bits
   must stay zero, unless a high class bit excludes class 7. *)
Definition missing k:=if k=?35 then 0 else if (k=?3)||(k=?99)||(k=?115) then 1 else 2.
Definition allowed k active a:=
 ((k=?115) && active) || negb (Z.testbit a (missing k)) || Z.testbit a 3 || Z.testbit a 4.
Lemma closed k r a b : allowed k r a=true -> allowed k r b=true ->
 allowed k r (Z.lor a b)=true.
Proof.
 unfold allowed. rewrite !Z.lor_spec,negb_orb,!orb_true_iff,!andb_true_iff. tauto.
Qed.
Lemma zero k r:allowed k r 0=true.
Proof. unfold allowed. rewrite Z.testbit_0_l. now destruct ((k=?115)&&r). Qed.
Lemma implies k r : allowed k r 7=true -> k=115 /\ r=true.
Proof.
 unfold allowed. assert (Z.testbit 7 (missing k)=true).
 { unfold missing. destruct (k=?35),((k=?3)||(k=?99)||(k=?115));reflexivity. }
 rewrite H. change ((((k=?115)&&r)||false||false||false)=true -> k=115 /\ r=true).
 rewrite !orb_false_r,andb_true_iff,Z.eqb_eq. auto.
Qed.
Fixpoint requires g idx:=
 match g with
 | Gate _ a r=>requires a idx || match offset r with None=>key r=?idx|_=>false end
 | _ => false end.
Fixpoint check k r idx v:=
 match v with
 | Blank _ _=>true
 | Mask _ c g=>allowed k r (upper (c mod 2^22)) || (known g k && negb (eligible g k)) || (negb r && requires g idx)
 | Union _ a b=>check k r idx a && check k r idx b end.
Definition sensor i:=id (GprLastImmPins.t1 (GprLastImmPins.pin i)).
Definition verify i := forallb (fun n=>let k:=Z.of_nat n in
 let run r:=check k r (sensor i) (bits (StqFastTypePins.port i)) in run true && run false) (seq 0 128).
Lemma wires i k r : (i<8)%nat -> 0<=k<128 -> check k r (sensor i) (bits (StqFastTypePins.port i))=true.
Proof.
 intros I K.
 assert (V:verify i=true) by (do 8 (destruct i;[vm_compute;reflexivity|]);lia).
 unfold verify in V. rewrite forallb_forall in V.
 specialize (V (Z.to_nat k) (proj2 (in_seq 128 0 (Z.to_nat k)) ltac:(lia))). cbv zeta in V.
 rewrite Z2Nat.id in V by lia. apply andb_true_iff in V. destruct r;tauto.
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Variable q:link.
Hypothesis Q:atwidth q 43.
Local Notation B := (PhysicalGuard.read d st).
Variable idx:Z.
Variable active:bool.
Hypothesis ACT:B idx active.
Lemma gate g : control (row_at cells) q g ->
  exists b, B (id (pin g)) b /\ (known g (code st q)=true -> b=eligible g (code st q)) /\ (requires g idx=true -> b=true -> active=true).
Proof.
 induction g as [l|l r|l c|l a A r];cbn [control known pin eligible requires].
 - intro T. exists (flag st (id l)). split;[exact (tap_bit _ _ H _ _ _ T)|split;intros;discriminate].
 - intros [R D]. exists false. split;[|split;[auto|discriminate]].
   exact (TrapLogic.band _ _ H _ _ _ _ _ false _ D eq_refl (tap_bit _ _ H _ _ _ R)).
 - intros [C D]. exists (code st q =? c). split;[|split;[auto|discriminate]].
   rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in C.
   assert (P:proper 7 (t q 43 11)) by (split;[exact Q|cbn [t offset size];lia]).
   destruct (good_tap d st H 7 _ ltac:(lia) P) as [V E].
   apply (compute _ _ H _ _ _ _ _ _ D). unfold ev,test,RV.resize,RV.cast. cbn [evalExpr sfbits].
   unfold ev in E. rewrite E.
   change (value 1 (Z.land ((Z.b2z ((code st q mod 2^7) =? (c mod 2^7)) mod 2) mod 2) 1)
           = value 1 (Z.b2z (code st q =? c))).
   fold (code st q) in V. rewrite (Z.mod_small _ _ V), (Z.mod_small c (2^7) ltac:(lia)).
   destruct (code st q =? c);reflexivity.
 - intros (K & T & R & D). destruct (A T) as (a0 & X & Y & Z0).
   destruct (good_tap d st H 1 r ltac:(lia) R) as [V E].
   destruct (bool1 _ V) as [b F]. rewrite F in E.
   exists (a0 && b). split;[exact (TrapLogic.band _ _ H _ _ _ _ _ _ _ D X E)|].
   split.
   + rewrite andb_true_iff,negb_true_iff. intros [U N]. now rewrite (Y U),N.
   + rewrite orb_true_iff,andb_true_iff. intros [U|U] [A0 B0];[exact (Z0 U A0)|].
     destruct r as [j s [o|] p n];cbn [key offset] in U;try discriminate.
     apply Z.eqb_eq in U. subst j. change (PhysicalGuard.read d st idx b) in E.
     rewrite B0 in E. destruct active;[reflexivity|]. unfold PhysicalGuard.read in ACT,E.
     rewrite ACT in E. discriminate.
Qed.
Definition result v := exists z, good d st 22 (op (root v)) z /\
 (check (code st q) active idx v=true -> allowed (code st q) active (upper z)=true).
Lemma masked l c g : control (row_at cells) q g ->
 drives l 22 (band (RV.lit 22 c) (spread (op (pin g)))) -> result (Mask l c g).
Proof.
 intros T D. destruct (gate _ T) as (b & A & F & R).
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
    destruct b;[|intros;apply zero]. intros [[Y|[J L]]|[J L]];[exact Y|specialize (F J);congruence|].
    specialize (R L eq_refl);congruence.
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
      unfold upper. rewrite Z.shiftr_lor. exact (closed _ _ _ _ (F E) (J L)).
Qed.
End Circuit.
End CsrPathClass.
