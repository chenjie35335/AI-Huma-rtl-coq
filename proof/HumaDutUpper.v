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
Import RdDecode.
Module Upper.
Definition upper x := x mod 128 = 23 \/ x mod 128 = 55.
Lemma low x f : pattern x f mod 128 = x mod 128.
Proof.
  destruct f;cbn [pattern];try reflexivity;
    rewrite !LdClass.low,LdClass.low_slice by lia;reflexivity.
Qed.
Lemma opcode x t : matches_word x t = true -> lit t mod 128 = x mod 128.
Proof.
  unfold matches_word. intros E. apply Z.eqb_eq in E. rewrite E.
  rewrite Z.mod_mod_divide by (exists 33554432;reflexivity). apply low.
Qed.
Lemma short x : pattern x Short mod 2^32 = x mod 128.
Proof.
  cbn [pattern]. unfold parts. rewrite bitSlice_alt by lia. unfold bitSlice'.
  rewrite Z.pow_0_r,Z.div_1_r. change ((Z.lor 0 ((x mod 128) mod 128)) mod 4294967296 = x mod 128).
  rewrite Z.lor_0_l,Z.mod_mod by lia. apply Z.mod_small. pose proof (Z.mod_pos_bound x 128 ltac:(lia));lia.
Qed.
Definition uimm x := bitSlice x 12 32 * 4096.
Definition au := Result.Normal (Tap 227995 32 None 468 5).
Definition lui := Result.Normal (Tap 21386 32 None 465 217).
Lemma exclude st x xs ys :
  forallb (fun r => let op := lit (RdPlan.key r) mod 128 in
    negb ((op =? 23) || (op =? 55))) xs = true ->
  upper x -> RdLookup.lookup st x (xs ++ ys) = RdLookup.lookup st x ys.
Proof.
  intros V U. induction xs as [|r tl IH];[reflexivity|].
  apply andb_true_iff in V as [V T]. cbn [app RdLookup.lookup].
  destruct (matches_word _ _) eqn:E;[|exact (IH T)].
  rewrite (opcode _ _ E) in V. destruct U as [P|P];rewrite P in V;discriminate V.
Qed.
Lemma select st x : upper x ->
  RdLookup.source st x = Some (if x mod 128 =? 23 then au else lui).
Proof.
  intro U. unfold RdLookup.source. rewrite <- (firstn_skipn 40 RdPlan.rows).
  rewrite exclude by (exact U || (vm_compute;reflexivity)).
  cbv beta iota zeta delta [skipn RdPlan.rows RdLookup.lookup RdPlan.key RdPlan.extra
    RdPlan.gates RdPlan.payload matches_word kind lit].
  rewrite short. destruct U as [->| ->];reflexivity.
Qed.
End Upper.
