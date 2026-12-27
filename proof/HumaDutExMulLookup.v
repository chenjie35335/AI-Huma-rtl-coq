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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutResult HumaDutResultPath HumaDutRdLookup HumaDutRdDecode
  HumaDutNoWrite HumaDutRdPlan HumaDutExMulChecker.
From Huma Require HumaMul HumaDutUpper.
Module ExMulLookup.
Import NoWrite RdDecode ExMulChecker.
Definition encoding x c :=
  x mod 128 = 51 /\ bitSlice x 12 15 = HumaMul.code c /\ bitSlice x 25 32 = 1.
Definition candidate c := Result.Normal
  (match c with
   | HumaMul.MUL => Tap 53558 64 (Some 0) 826 353
   | HumaMul.MULH => Tap 55066 64 (Some 32) 826 354
   | HumaMul.MULHSU => Tap 56715 65 (Some 32) 826 355
   | HumaMul.MULHU => Tap 53558 64 (Some 32) 826 353
   end).
Lemma non_r st x xs ys :
  forallb (fun r => negb (lit (RdPlan.key r) mod 128 =? 51)) xs = true ->
  x mod 128 = 51 -> RdLookup.lookup st x (xs ++ ys) = RdLookup.lookup st x ys.
Proof.
  intros V U. induction xs as [|r tl IH];[reflexivity|].
  apply andb_true_iff in V as [V T]. cbn [app RdLookup.lookup].
  destruct (matches_word _ _) eqn:E;[|exact (IH T)].
  rewrite (HumaDutUpper.Upper.opcode _ _ E),U in V. discriminate.
Qed.
Lemma lookup st x c : encoding x c -> RdLookup.source st x = Some (candidate c).
Proof.
  intros [O [F H]].
  assert (R:bitSlice x 0 7 = 51).
  { rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.div_1_r. exact O. }
  assert (D:pattern x Rtype = parts 1
      (parts (parts 0 (HumaMul.code c) 10 3) (parts 0 51 5 7) 13 12) 7 25).
  { cbn [pattern]. rewrite F,R,H. reflexivity. }
  unfold RdLookup.source.
  rewrite <- (firstn_skipn 6 RdPlan.rows). rewrite non_r by (exact O || (vm_compute;reflexivity)).
  change (RdLookup.lookup st x (firstn 8 (skipn 6 RdPlan.rows) ++ skipn 14 RdPlan.rows) = Some (candidate c)).
  remember (skipn 14 RdPlan.rows) as tail. clear Heqtail.
  cbv beta iota zeta delta [firstn skipn app RdPlan.rows RdLookup.lookup RdPlan.key RdPlan.extra
    RdPlan.gates RdPlan.payload matches_word kind lit].
  rewrite D. destruct c;reflexivity.
Qed.
Lemma upper65 z :
  (z mod 2^65 / 2^32) mod 2^32 = (z / 2^32) mod 2^32.
Proof.
  rewrite <- (HumaMul.halves (z mod 2^65)). rewrite Z.mod_mod_divide; [apply HumaMul.halves|exists 2;reflexivity].
Qed.
Lemma result d st c : observed d st ->
  ResultPath.payload st (candidate c) = HumaMul.expected c (word st 215200) (word st 215215).
Proof.
  intro H. destruct c; cbn [candidate ResultPath.payload pick offset key];
    first [rewrite (unsigned_product _ _ H)|rewrite (signed_product _ _ H)|rewrite (mixed_product _ _ H)];
    rewrite bitSlice_alt by lia; unfold bitSlice'.
  - rewrite Z.div_1_r,Z.mod_mod_divide; [reflexivity|exists (2^32);reflexivity].
  - change (((HumaMul.product HumaMul.MULH (word st 215200) (word st 215215) mod 2^64)/2^32) mod 2^32 =
      HumaMul.expected HumaMul.MULH (word st 215200) (word st 215215)).
    apply HumaMul.halves.
  - apply upper65.
  - apply HumaMul.halves.
Qed.
Theorem write d st x c pc : observed d st -> encoding x c ->
  UValue.write st x pc = Some (HumaMul.expected c (word st 215200) (word st 215215)).
Proof.
  intros H K. unfold UValue.write. rewrite (proj1 K),(lookup st _ _ K). cbn [option_map].
  now rewrite (result d st c H).
Qed.
End ExMulLookup.
