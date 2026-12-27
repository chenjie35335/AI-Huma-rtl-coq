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
Module NpcDeepVector.
Import StqFastTypeTree StqFastTypeGate.
(* The three loose decode pins feed only bits 8 and 12. Neither bit selects
   the FU, the immediate format, nor the funct3 path. *)
Definition observe z := Z.land z 4189951.
Fixpoint known g k :=
 match g with
 | Loose _=>false | Off _ _=>true | Compare _ _=>true
 | Gate _ a _=>known a k && negb (eligible a k) end.
Fixpoint exact_at v k :=
 match v with
 | Blank _ _=>true
 | Mask _ c g=>(observe (c mod 2^22) =? 0) || known g k
 | Union _ a b=> exact_at a k && exact_at b k end.
Fixpoint eval_at v k :=
 match v with
 | Blank _ _=>0
 | Mask _ c g=>if eligible g k then observe (c mod 2^22) else 0
 | Union _ a b=>Z.lor (eval_at a k) (eval_at b k) end.
Definition legal k := k=99 \/ k=103 \/ k=111.
Definition ctrl k := if k=?99 then 577672 else if k=?103 then 373892 else 209922.
Lemma wires i k : (i<8)%nat -> legal k ->
 let v:=bits (StqFastTypePins.port i) in exact_at v k=true /\ eval_at v k=observe (ctrl k).
Proof. intros I [->|[->| ->]];do 8 (destruct i;[vm_compute;split;reflexivity|]);lia. Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Variable q:link.
Hypothesis Q:atwidth q 43.
Local Notation B := (PhysicalGuard.read d st).
Lemma gate g : control (row_at cells) q g ->
  exists b, B (id (pin g)) b /\ (known g (code st q)=true -> b=eligible g (code st q)).
Proof.
 induction g as [l|l r|l c|l a A r];cbn [control known pin eligible].
 - intro T. exists (flag st (id l)). split;[exact (tap_bit _ _ H _ _ _ T)|intros;discriminate].
 - intros [R D]. exists false. split;[|auto].
   exact (TrapLogic.band _ _ H _ _ _ _ _ false _ D eq_refl (tap_bit _ _ H _ _ _ R)).
 - intros [C D]. exists (code st q =? c). split;[|auto].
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
   rewrite andb_true_iff,negb_true_iff. intros [U N]. now rewrite (Y U),N.
Qed.
Definition result v := exists z, good d st 22 (op (root v)) z /\
  (exact_at v (code st q)=true -> observe z=eval_at v (code st q)).
Lemma masked l c g : control (row_at cells) q g ->
 drives l 22 (band (RV.lit 22 c) (spread (op (pin g)))) -> result (Mask l c g).
Proof.
 intros T D. destruct (gate _ T) as (b & A & F).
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
  - cbn [exact_at eval_at]. rewrite orb_true_iff,Z.eqb_eq. intros [M|M].
    + destruct b,(eligible g (code st q));rewrite ?M;reflexivity.
    + rewrite (F M). destruct (eligible g (code st q));reflexivity.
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
      cbn [exact_at eval_at]. rewrite andb_true_iff. intros [E L].
      specialize (F E). specialize (J L). unfold observe in *.
      rewrite Z.land_lor_distr_l. now rewrite F,J.
Qed.
End Circuit.
End NpcDeepVector.
