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
From Huma Require Import HumaDutGprPositiveMask.
From Huma Require Import HumaDutGprPositivePins.
From Huma Require Import HumaDutGprPositiveBit.
From Huma Require Import HumaDutGprPositiveOp.
From Huma Require Import HumaDutGprPositiveFields.
From Huma Require Import HumaDutGprPositiveFlow HumaDutStqFastTypeFault.
From Huma Require Import HumaDutGprPositiveReplay HumaDutGprAddr HumaDutRdPlan HumaDutRdLookup
 HumaDutRdDecode HumaDutNoWrite HumaDutUpper HumaDutResultRd HumaDutLoadDecode HumaDutUValue.
Module GprPositiveLookup.
Import GprPositiveOp.
Definition legal o f g :=
  o=23 \/ o=55 \/
  (o=51 /\ (g=0 \/ g=1 \/ (g=32 /\ (f=0 \/ f=5)))) \/
  (o=19 /\ ((f<>1 /\ f<>5) \/ g=0 \/ (g=32 /\ f=5))).
Definition encoding x := legal (x mod 128) (bitSlice x 12 15) (bitSlice x 25 32).
Lemma writes x : encoding x -> writer (x mod 128).
Proof. unfold encoding,legal,writer,GprPositivePins.codes. cbn [In]. intuition congruence. Qed.
Definition match_b o f g r :=
  let k:=RdPlan.key r in
  let result:=match NoWrite.kind k with
   | NoWrite.Rtype => Some (parts g (parts (parts 0 f 10 3) (parts 0 o 5 7) 13 12) 7 25)
   | NoWrite.Code => Some (parts (parts 0 f 17 3) (parts 0 o 5 7) 20 12)
   | NoWrite.Short => Some (parts 0 o 25 7)
   | _=>None end in
  match result,RdPlan.extra r with
  | Some z,[] => NoWrite.lit k =? z mod 2^32
  | _,_=>false end.
Definition hit o f g := existsb (match_b o f g) RdPlan.rows.
Lemma checked : forallb (fun n =>
  let f:=Z.of_nat n in hit 23 f 0 && hit 55 f 0 &&
  hit 51 f 0 && hit 51 f 1 &&
  (negb ((f=?0)||(f=?5)) || hit 51 f 32) &&
  hit 19 f 0 && (negb (f=?5) || hit 19 f 32)) (seq 0 8) = true.
Proof. vm_compute;reflexivity. Qed.
Definition ignore7 o f := existsb (fun r =>
  match NoWrite.kind (RdPlan.key r) with
  | NoWrite.Rtype => false | _=>match_b o f 0 r end) RdPlan.rows.
Lemma unneeded o f g : ignore7 o f=true -> hit o f g=true.
Proof.
  unfold ignore7,hit. rewrite !existsb_exists.
  intros (r & I & E). exists r. split;[exact I|]. unfold match_b in *.
  destruct (NoWrite.kind (RdPlan.key r));try discriminate;exact E.
Qed.
Lemma full x : encoding x ->
  existsb (match_b (x mod 128) (bitSlice x 12 15) (bitSlice x 25 32)) RdPlan.rows=true.
Proof.
  set (o:=x mod 128). set (f:=bitSlice x 12 15). set (g:=bitSlice x 25 32).
  change (legal o f g -> hit o f g=true).
  assert (F:0<=f<8) by exact (bitSlice_bounds 12 15 x).
  assert (G:0<=g<128) by exact (bitSlice_bounds 25 32 x).
  pose proof (proj1 (forallb_forall _ _) checked (Z.to_nat f) ltac:(apply in_seq;lia)) as T.
  cbv beta zeta in T. rewrite Z2Nat.id in T by lia.
  rewrite !andb_true_iff,!orb_true_iff,!negb_true_iff,orb_false_iff,!Z.eqb_neq in T.
  assert (U:forallb (fun n => let y:=Z.of_nat n in
    ignore7 23 y && ignore7 55 y && ((y=?1)||(y=?5)||ignore7 19 y)) (seq 0 8)=true).
  { vm_compute;reflexivity. }
  pose proof (proj1 (forallb_forall _ _) U (Z.to_nat f) ltac:(apply in_seq;lia)) as A.
  cbv beta zeta in A. rewrite Z2Nat.id in A by lia. rewrite !andb_true_iff,!orb_true_iff,!Z.eqb_eq in A.
  intros [->|[->|[[-> W]|[-> W]]]];[apply unneeded;tauto|apply unneeded;tauto| |].
  - destruct W as [->|[->|[-> K]]];intuition congruence.
  - destruct W as [K|[->|[-> K]]];[apply unneeded;tauto|tauto|intuition congruence].
Qed.
Lemma gates st gs x y : y<>None -> RdPlan.gates st gs (Some x) y<>None.
Proof.
  induction gs as [|[k b] gs IH];cbn [RdPlan.gates];[discriminate|].
  destruct b,(flag st k);auto.
Qed.
Lemma positive st x xs :
  existsb (match_b (x mod 128) (bitSlice x 12 15) (bitSlice x 25 32)) xs=true ->
  RdLookup.lookup st x xs<>None.
Proof.
  induction xs as [|r xs IH];[discriminate|]. cbn [existsb RdLookup.lookup].
  rewrite orb_true_iff. intros [A|B].
  - assert (Q:bitSlice x 0 7=x mod 128).
    { rewrite bitSlice_alt by lia. unfold bitSlice'. now rewrite Z.div_1_r. }
    unfold match_b in A. unfold RdDecode.matches_word.
    destruct (NoWrite.kind (RdPlan.key r));try discriminate;
      destruct (RdPlan.extra r);try discriminate;
      cbn [RdDecode.pattern];rewrite Q,A;discriminate.
  - destruct (RdDecode.matches_word _ _);[apply gates|];exact (IH B).
Qed.
Theorem selected st x : encoding x -> RdLookup.source st x<>None.
Proof. intro T. exact (positive _ _ _ (full _ T)). Qed.
Lemma address st x : encoding x -> ResultRd.trapped st=false -> LoadDecode.accepted st=true ->
  GprAddr.rd st x=bitSlice x 7 12.
Proof.
  intros T R A. unfold GprAddr.rd. rewrite R,A.
  pose proof (selected st x T) as Q. destruct (RdLookup.source st x);congruence.
Qed.
End GprPositiveLookup.
