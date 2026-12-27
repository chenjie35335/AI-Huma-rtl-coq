From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutLdEnable HumaDutPriority.
Import LdEnable.
From Huma Require Import HumaDutLdTrace HumaDutCommit HumaDutCsrEvent HumaDutLoadHistory
  HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadAddress HumaDutNpcFetch.
Import LoadLogic.
From Huma Require Import HumaDutReadTree HumaDutReadRoute HumaDutReadZero.
From Huma Require Import HumaDutPc. Import PhysicalPc.
From Huma Require Import HumaDutLdClass HumaDutResultRd.
From Huma Require Import HumaDutRobWrite HumaDutRobMask HumaDutWritePath HumaDutChecker
 HumaDutFetchLine HumaDutRobFlags HumaDutResultPath.
From Huma Require Import HumaDutSlotsBank0 HumaDutCapture0.
From Huma Require Import HumaDutNoWrite HumaDutResult HumaDutResultCommon HumaDutResultGraph
  HumaDutLdStep HumaDutWbBase HumaDutPrf.
Import NoWrite.
From Huma Require Import HumaDutRdDecode HumaDutRdPlan HumaDutRdLookup HumaDutRdStep.
From Huma Require Import HumaDutUpper HumaDutSeqTotal HumaDutSeqCompare HumaDutSeqBranches.
Import Upper RdDecode.
Module UJump.
Definition link := Result.Normal (Tap 230705 32 None 109 846).
Definition jump x := x mod 128 = 103 \/ x mod 128 = 111.
Definition code x := pattern x Code mod 2^32.
Lemma low_code x : code x mod 128 = x mod 128.
Proof. unfold code. rewrite Z.mod_mod_divide by (exists 33554432;reflexivity). apply Upper.low. Qed.
Lemma distinct x t : jump x -> ~jump t -> (t =? x) = false.
Proof. intros A B. apply Z.eqb_neq. intros ->. contradiction. Qed.
Lemma route st x xs ys :
  forallb (fun r => let op := lit (RdPlan.key r) mod 128 in
    negb ((op =? 103) || (op =? 111))) xs = true ->
  jump x -> RdLookup.lookup st x (xs ++ ys) = RdLookup.lookup st x ys.
Proof.
  intros V U. induction xs as [|r tl IH];[reflexivity|].
  apply andb_true_iff in V as [V T]. cbn [app RdLookup.lookup].
  destruct (matches_word _ _) eqn:E;[|exact (IH T)].
  rewrite (opcode _ _ E) in V. destruct U as [P|P];rewrite P in V;discriminate V.
Qed.
Lemma target st x : jump x ->
  RdLookup.source st x =
    if 103 =? code x then (if flag st 215360 then Some link else None)
    else if 111 =? x mod 128 then (if flag st 215170 then Some link else None) else None.
Proof.
  intro U. unfold RdLookup.source. rewrite <- (firstn_skipn 38 RdPlan.rows).
  rewrite route by (exact U || (vm_compute;reflexivity)).
  cbv beta iota zeta delta [skipn RdPlan.rows RdLookup.lookup RdPlan.key RdPlan.extra
    RdPlan.gates RdPlan.payload matches_word kind lit].
  rewrite short. fold (code x).
  destruct U as [P|P].
  - rewrite P. destruct (103 =? code x),(flag st 215360);reflexivity.
  - assert (E:(103 =? code x) = false).
    { apply Z.eqb_neq. intro C. rewrite <- low_code,<- C in P. discriminate P. }
    rewrite E,P. destruct (flag st 215170);reflexivity.
Qed.
Lemma accepted d st (H:observed d st) :
  PhysicalGuard.active st -> word st 208728 = 0 -> word st 99521 = 0 ->
  let x := word st 209152 in jump x ->
  RdLookup.source st x = if (103 =? code x) || (111 =? x mod 128) then Some link else None.
Proof.
  intros A I N x U. rewrite target by exact U.
  pose proof (SeqTotal.resolve d st H A I N) as R. fold x in R.
  unfold SeqBranches.redirect,SeqCompare.decision,SeqTotal.redirect in R.
  assert (O:LoadHistory.opcode x = x mod 128).
  { unfold LoadHistory.opcode. rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.pow_0_r,Z.div_1_r. reflexivity. }
  assert (K:LoadHistory.key x = code x) by exact (eq_sym (LoadHistory.canonical st)).
  rewrite O,K in R.
  assert (J:jump (code x)) by (unfold jump;rewrite low_code;exact U).
  rewrite (distinct x 0x30200073 U ltac:(intros [B|B];discriminate B)),(distinct x 0x10200073 U ltac:(intros [B|B];discriminate B)) in R.
  rewrite (distinct (code x) 28771 J ltac:(intros [B|B];discriminate B)),
    (distinct (code x) 24675 J ltac:(intros [B|B];discriminate B)),
    (distinct (code x) 20579 J ltac:(intros [B|B];discriminate B)),
    (distinct (code x) 16483 J ltac:(intros [B|B];discriminate B)),
    (distinct (code x) 4195 J ltac:(intros [B|B];discriminate B)),
    (distinct (code x) 99 J ltac:(intros [B|B];discriminate B)) in R.
  destruct (103 =? code x).
  - rewrite R. reflexivity.
  - destruct (111 =? x mod 128);[cbn [andb] in R;rewrite R|];reflexivity.
Qed.
End UJump.
