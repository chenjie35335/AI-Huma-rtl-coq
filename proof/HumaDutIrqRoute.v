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
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPc.
From Huma Require Import HumaDutTrapLogic HumaDutIrqTarget HumaDutTrapPriority HumaDutWbBase.
From Huma Require Import HumaCsr HumaCsrChecker HumaDutCauseCode HumaDutIrqEnabled
  HumaDutIrqAllow HumaDutIrqCandidates HumaDutIrqPack HumaDutIrqDeleg HumaDutEdge.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutIrqSources HumaDutIrqWinner HumaDutModeRef HumaDutIrqCapture.
Module IrqRoute.
Import IrqSources IrqCandidates IrqEnabled IrqAllow.
Lemma shift d st a x y :
  ev d st a = value 12 x -> rd d st 208710 = value 4 y ->
  ev d st (RV.resize 12 (VExprBinOp VBinShr a (node 208710))) =
    value 12 (Z.land ((Z.shiftr (x mod 2^12) (y mod 2^4) mod 2^12) mod 2^12) (Z.ones 12)).
Proof.
  intros X Y. unfold ev,RV.resize,RV.cast,node. cbn [evalExpr]. unfold ev in X. unfold rd in Y.
  rewrite X,Y. reflexivity.
Qed.
Theorem sampled start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  ModeRef.delegate st = Z.testbit (mask old) (CsrIrq.cause st).
Proof.
  intros L old st. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (IrqSample.captured _ _ _ _ L) as [_ [_ [_ D]]]. fold st old in D.
  pose proof (IrqPack.soft_value d st H 232772 846 806 12 ltac:(vm_compute;auto) (or_introl eq_refl)) as X.
  rewrite D in X. fold (deleg old) (mask old) in X.
  pose proof (CsrIrq.code d st H) as C.
  pose proof (read_at d st H 208710 4 134 46 _ ltac:(vm_compute;auto) C) as R.
  pose proof (shift d st _ _ _ X R) as S.
  pose proof (compute _ _ H 224307 12 156 944 (VExprBinOp VBinShr (IrqPack.soft 12 232772 846 806) (node 208710))
    _ ltac:(vm_compute;reflexivity) S) as V.
  unfold ModeRef.delegate,TrapLogic.bit_set. cbn [pick key offset].
  rewrite Reclaim.extract by lia. unfold word at 1. fold st in V.
  rewrite (WbBase.observed_pin _ _ _ _ _ V).
  change (Z.testbit (Z.land ((Z.shiftr (mask old mod 2^12) (CsrIrq.cause st mod 2^4) mod 2^12) mod 2^12) (Z.ones 12)) 0 = Z.testbit (mask old) (CsrIrq.cause st)).
  rewrite Z.land_spec,!Z.mod_pow2_bits_low,Z.shiftr_spec,Z.add_0_l by lia.
  unfold mask. rewrite (Z.mod_small _ _ (proj1 C)),(Z.mod_small _ _ (IrqSample.bound (deleg old) 0x222 12 ltac:(lia) eq_refl)).
  apply andb_true_r.
Qed.
Definition to_s e := match e with Supervisor _ => true | _ => false end.
Definition is_m e := match e with Machine _ => true | _ => false end.
Lemma selected m s d a b :
  let x := spec_irq m (gate a (HumaCsr.split s (source_s d) false))
                      (gate b (HumaCsr.split s (source_s d) true)) in
  Z.testbit (Z.land d 0x222) (Z.of_N (event_code x)) = to_s x.
Proof.
  cbn zeta. unfold spec_irq,source_s,gate,HumaCsr.split. cbn [sw ti ex].
  destruct (ex m);[rewrite Z.land_spec;apply andb_false_r|].
  destruct (sw m);[rewrite Z.land_spec;apply andb_false_r|].
  destruct (ti m);[rewrite Z.land_spec;apply andb_false_r|].
  unfold candidate_bit. rewrite !Z.mod_pow2_bits_low by lia.
  destruct (Z.testbit d 1) eqn:S,(Z.testbit d 5) eqn:T,(Z.testbit d 9) eqn:E;
    cbn [Bool.eqb];rewrite ?andb_false_r,?andb_true_r;
    repeat match goal with
    | |- context [if ?q then _ else _] => destruct q
    end;
    cbn [event_code to_s Z.of_N];rewrite Z.land_spec;
    rewrite ?S,?T,?E;first [reflexivity|apply andb_false_r].
Qed.
Theorem delegate start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  ModeRef.delegate (fst (snapshots (S j))) = to_s (spec_event (fst (snapshots j))).
Proof.
  intro L. rewrite (sampled _ _ _ _ L),(IrqWinner.reference _ _ _ _ L).
  apply selected.
Qed.
Lemma direction m u d : has_code (spec_irq m u d) = true ->
  negb (to_s (spec_irq m u d)) = (any m || any u).
Proof.
  unfold spec_irq,any.
  destruct (ex m),(sw m),(ti m);try reflexivity.
  destruct (ex u),(sw u),(ti u);try reflexivity.
  destruct (ex d),(sw d),(ti d);try reflexivity;discriminate.
Qed.
Lemma machine m s : is_m (dut_irq m s) = any m.
Proof. unfold dut_irq,any. destruct (sw m),(ti m),(ex m);try reflexivity.
  destruct (ex s),(ti s),(sw s);reflexivity.
Qed.
End IrqRoute.
