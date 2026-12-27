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
From Huma Require Import HumaDutSqNextControl HumaDutSqNextPermit HumaDutMemReadyPermit
 HumaDutStqFastTypeOpen HumaDutStqFastTypeScPath HumaDutReclaim HumaDutCsrIrq HumaDutSqNextPins
 HumaDutLoadAddress HumaDutArbBus HumaDutStqTrace HumaDutReadRoute.
From Huma Require Import HumaDutStqFastTypeScMask HumaDutStqFastTypeScCert HumaDutStqFastTypeScEncoder HumaDutGprPermitPins.
From Huma Require Import HumaDutNpcBankCheck HumaDutResultCheck.

From Huma Require Import HumaDutStqFastTypeScEncoder.
Module PipelineLoadHeldMmEncoded.
Definition pages:=[386; 388; 391; 392; 395; 403; 406; 411; 415; 417; 418; 420; 427; 431; 433; 436; 440; 443; 447; 451; 452; 455; 456; 458; 463; 465; 467; 471; 473; 475; 478; 481; 482; 484; 486; 487; 493; 501; 502; 503; 504; 505; 508; 510; 512; 514; 518; 520; 521; 523; 524; 526; 528; 532; 535; 538; 539; 541]%nat.
Definition memo := map (fun n=>existsb (Nat.eqb n) pages) (seq 0 560).
Import StqFastTypeScMask.
Definition selected:=L 129069 383 730.
Definition encoder:=L 129143 541 200.
Definition bottom:=L 129071 384 197.
Definition ports:=combine [(L 129073 386 179);(L 129074 388 231);(L 129075 391 358);(L 129076 392 790);(L 129077 395 548);(L 129078 403 205);(L 129079 406 489);(L 129080 411 528);(L 129081 415 694);(L 129082 417 28);(L 129084 418 644);(L 129085 420 506);(L 129086 427 543);(L 129087 431 209);(L 129088 433 441);(L 129090 436 749);(L 129091 440 467);(L 129092 443 401);(L 129093 447 374);(L 129094 451 175);(L 129096 451 775);(L 129097 452 808);(L 129098 455 247);(L 129099 456 849);(L 129100 458 349);(L 129102 463 206);(L 129103 465 201);(L 129104 467 360);(L 129105 471 39);(L 129106 473 298);(L 129108 475 124);(L 129109 478 28);(L 129110 481 749);(L 129111 482 631);(L 129112 484 31);(L 129114 486 185);(L 129115 487 221);(L 129116 493 60);(L 129117 501 149);(L 129118 501 559);(L 129119 502 280);(L 129120 502 847);(L 129121 503 740);(L 129122 504 491);(L 129123 505 465);(L 129125 508 463);(L 129126 510 1150);(L 129127 512 95);(L 129128 514 210);(L 129129 518 142);(L 129131 520 221);(L 129132 521 636);(L 129133 523 498);(L 129134 524 537);(L 129135 526 263);(L 129137 528 126);(L 129138 532 933);(L 129139 535 470);(L 129140 538 285);(L 129141 539 856);(L 129143 541 200)] (map snd StqFastTypeScCert.ports).
Lemma shape:atwidth selected 64.
Proof. vm_compute;auto. Qed.
Fixpoint expr p i := match p with
 | Zero w=>RV.lit w 0 | Probe=>tap_expr 1 (t selected 64 i)
 | Join u v=>join (width u+width v) (width v) (expr u i) (expr v i) end.
Definition chosen st i := Z.testbit (word st (id selected)) i.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma read i p : valid p -> 0<=i<64 ->
 good d st (width p) (expr p i) (num p (chosen st i)).
Proof.
 induction p as [n| |a A b B];cbn [valid width expr num];intros V I.
 - split;[split;[lia|apply Z.pow_pos_nonneg;lia]|reflexivity].
 - pose proof (RobFlags.bit_at d st H (t selected 64 i)
      ltac:(split;[exact shape|cbn [t offset size];lia])) as F.
   change (ev d st (tap_expr 1 (t selected 64 i))=value 1
     (Z.b2z (bitSlice (word st (id selected)) i (i+1)=?1))) in F.
   rewrite Reclaim.extract in F by lia. split;[destruct (chosen _ _);cbn;lia|exact F].
 - destruct V as (P & Q & R & S). exact (LoadAddress.combine _ _ _ _ _ _ _ _ R S (A P I) (B Q I)).
Qed.
Definition mask st i := if chosen st i then i else 0.
Lemma piece i p : certified i p -> 0<=i<64 ->
 good d st 6 (expr p i) (mask st i).
Proof.
 intros (V & W & X & Y) I. pose proof (read i p V I) as R. rewrite W in R.
 unfold mask. destruct (chosen st i);[now rewrite X in R|now rewrite Y in R].
Qed.
End Circuit.
Fixpoint ok i l ps :=
 match ps with
 | [] => i=64 /\ id l=id encoder
 | (r,p)::ts=>i<64 /\ certified i p /\ drives r 6 (VExprBinOp VBinBOr (op l) (expr p i)) /\ ok (i+1) r ts
 end.
Fixpoint verify (f:ResultCheck.lookup_fn) i l ps :=
 match ps with
 | [] => (i=?64) && (id l=?id encoder)
 | (r,p)::ts=>(i<?64) && StqFastTypeScCert.legal p && (width p=?6) && (num p true=?i) && (num p false=?0) &&
    NpcBankCheck.drive f r 6 (VExprBinOp VBinBOr (op l) (expr p i)) && verify f (i+1) r ts
 end.
Lemma extract i l ps : verify (ResultCheck.cache memo) i l ps=true -> ok i l ps.
Proof.
 revert i l. induction ps as [|[r p] ps IH];intros i l;cbn [verify ok].
 - rewrite andb_true_iff,!Z.eqb_eq;auto.
 - rewrite !andb_true_iff,Z.ltb_lt,!Z.eqb_eq. intros [[[[[[A B] C] D] E] F] G].
   exact (conj A (conj (conj (StqFastTypeScCert.sound _ B) (conj C (conj D E)))
    (conj (NpcBankCheck.drive_ok _ _ _ _ F) (IH _ _ G)))).
Qed.

Lemma cert:ok 3 bottom ports.
Proof. apply extract. vm_compute;reflexivity. Qed.
Import StqFastTypeScEncoder.
Definition low := (Join (Zero 5) Probe).
Definition high := (Join (Zero 4) (Join Probe (Zero 1))).
Lemma seed_ok :drives bottom 6 (VExprBinOp VBinBOr (expr low 1) (expr high 2)).
Proof. vm_compute;reflexivity. Qed.
Section Logic.


Variables d st:State.
Hypothesis H:observed d st.
Variable x:Z.
Hypothesis X:0<=x<64.
Hypothesis V:forall i,0<=i<64 -> chosen st i=(i=?x).
Lemma forward ps i l : ok i l ps -> 0<=i ->
 atwidth l 6 -> word st (id l)=running x i -> word st (id encoder)=x.
Proof.
 revert i l. induction ps as [|[r p] ps IH];intros i l T A W Y.
 - destruct T as [-> R]. rewrite R in Y. unfold running in Y.
   rewrite (proj2 (Z.ltb_lt x 64) ltac:(lia)) in Y. exact Y.
 - destruct T as [B [C [D U]]].
   apply (IH _ _ U ltac:(lia) (width_of _ _ _ D)).
   rewrite (merge _ _ H _ _ _ _ _ D (PhysicalPc.get d st H _ _ _ _ W) (piece _ _ H i p C ltac:(lia))).
   unfold mask. rewrite Y,V by lia. apply increment;lia.
Qed.
Theorem encoded : word st (id encoder)=x.
Proof.
 pose proof (seed_ok) as D.
 apply (forward _ _ _ (cert) ltac:(lia) (width_of _ _ _ D)).
 rewrite (merge _ _ H _ _ _ _ _ D
  (piece _ _ H 1 low ltac:(vm_compute;repeat constructor) ltac:(lia))
  (piece _ _ H 2 high ltac:(vm_compute;repeat constructor) ltac:(lia))).
 unfold mask. rewrite !V by lia.
 change (running x 3) with (running x (2+1)). rewrite <- (increment x 2 X ltac:(lia)). change (running x 2) with (running x (1+1)). rewrite <- (increment x 1 X ltac:(lia)).
 assert (U:running x 1=0).
 { unfold running. destruct (x<?1) eqn:T;[apply Z.ltb_lt in T;lia|reflexivity]. }
 now rewrite U,Z.lor_0_l.
Qed.
End Logic.
End PipelineLoadHeldMmEncoded.

