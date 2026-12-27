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
Module PipelineFenceVector.
Import StqFastTypeTree StqFastTypeGate NpcDeepVector.
Section Trace.
Variables off yes:Z.
Fixpoint check v:=
 match v with
 | Blank _ _=>true
 | Mask _ c g=> (upper (c mod 2^22) =? 0) || (known g 15 && negb (eligible g 15)) ||
   (id (pin g)=?off) || (id (pin g)=?yes)
 | Union _ a b=>check a && check b end.
Fixpoint expect v:=
 match v with
 | Blank _ _=>0
 | Mask _ c g=>if id (pin g)=?yes then upper (c mod 2^22) else 0
 | Union _ a b=>Z.lor (expect a) (expect b) end.
Variables d st:State.
Hypothesis H:observed d st.
Variable q:link.
Hypothesis Q:atwidth q 43.
Hypothesis K:code st q=15.
Hypothesis N:PhysicalGuard.read d st off false.
Hypothesis EY:PhysicalGuard.read d st yes true.
Definition result v := exists z, good d st 22 (op (root v)) z /\
 (check v=true -> upper z=expect v).
Lemma masked l c g : control (row_at cells) q g ->
 drives l 22 (band (RV.lit 22 c) (spread (op (pin g)))) -> result (Mask l c g).
Proof.
 intros T D. destruct (NpcDeepVector.gate _ _ H q Q _ T) as (b & A & F).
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

  - cbn [check expect]. rewrite K in F.
    destruct (id (pin g)=?yes) eqn:D1.
    + apply Z.eqb_eq in D1. rewrite D1 in A. destruct b;[reflexivity|].
      unfold PhysicalGuard.read in A,EY. rewrite A in EY. discriminate.
    + rewrite orb_false_r,!orb_true_iff,andb_true_iff,negb_true_iff.
      destruct b;[|reflexivity]. intros [[B|[C1 C2]]|B].
      * now apply Z.eqb_eq.
      * specialize (F C1). congruence.
      * apply Z.eqb_eq in B. rewrite B in A. unfold PhysicalGuard.read in A,N. rewrite A in N. discriminate.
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
      cbn [expect]. rewrite <- (F E), <- (J L). unfold upper. now rewrite Z.shiftr_lor.
Qed.
End Trace.
Record entry:=Pins {cmp:link;neq:link;eq1:link;fence:link;fencei:link}.
Definition pins i:=nth i [
 Pins (L 133335 394 56) (L 133327 394 55) (L 133341 394 57) (L 133329 400 84) (L 133350 400 85);
 Pins (L 135890 394 118) (L 135875 394 117) (L 135892 394 119) (L 135884 401 14) (L 135900 401 15);
 Pins (L 138413 394 180) (L 138405 394 179) (L 138418 394 181) (L 138406 401 54) (L 138419 401 55);
 Pins (L 140911 394 242) (L 140901 394 241) (L 140912 394 243) (L 140907 401 94) (L 140913 401 95);
 Pins (L 143399 394 304) (L 143386 394 303) (L 143403 394 305) (L 143390 401 134) (L 143405 401 135);
 Pins (L 145927 394 366) (L 145919 394 365) (L 145935 394 367) (L 145921 401 174) (L 145945 401 175);
 Pins (L 148470 394 428) (L 148447 394 427) (L 148480 394 429) (L 148451 401 214) (L 148490 401 215);
 Pins (L 151012 394 490) (L 151006 394 489) (L 151018 394 491) (L 151011 401 254) (L 151023 401 255)] ( Pins (L 133335 394 56) (L 133327 394 55) (L 133341 394 57) (L 133329 400 84) (L 133350 400 85)).
Lemma verified i:(i<8)%nat ->
 let p:=pins i in let x:=StqFastTypePins.port i in let q:=queue x in let v:=bits x in
 drives (cmp p) 1 (test q 15) /\
 drives (neq p) 1 (VExprBinOp VBinNEq (tap_expr 3 (t q 43 23)) (RV.lit 3 1)) /\
 drives (eq1 p) 1 (VExprBinOp VBinEq (tap_expr 3 (t q 43 23)) (RV.lit 3 1)) /\
 drives (fence p) 1 (band (op (cmp p)) (op (neq p))) /\
 drives (fencei p) 1 (band (op (cmp p)) (op (eq1 p))) /\
 check (id (fencei p)) (id (fence p)) v=true /\ expect (id (fence p)) v=8 /\
 check (id (fence p)) (id (fencei p)) v=true /\ expect (id (fencei p)) v=13.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor|]);lia. Qed.
End PipelineFenceVector.
