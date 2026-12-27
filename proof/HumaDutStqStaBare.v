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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
Import StqUpdate StqWrite StqTrace.
From Huma Require Import HumaDutStqStaTrRows HumaDutStqStaTrMux HumaDutLoadAddress.
Import StqStaTrRows LoadLogic.
Module StqStaBare.
Record route := Route {
  resp:reply; request:pin; active:pin; direct:pin; req_ok:pin; ok_addr:pin;
  ok_hit:pin; ok_resp:pin; ok_tag:pin; translated:pin }.
Definition t0 := Route r0 (Pin 282261 510 1160) (Pin 92772 512 243) (Pin 92735 514 280) (Pin 282259 510 1159) (Pin 96043 514 281) (Pin 96046 518 212) (Pin 96044 801 379) (Pin 96042 512 106) (Pin 285405 801 626).
Definition t1 := Route r1 (Pin 282250 510 1164) (Pin 93304 512 534) (Pin 93270 515 1) (Pin 282248 510 1163) (Pin 96059 515 2) (Pin 96062 518 301) (Pin 96060 805 135) (Pin 96058 512 397) (Pin 284880 805 580).
Definition t2 := Route r2 (Pin 282239 510 1168) (Pin 94045 512 825) (Pin 94007 516 1) (Pin 282237 510 1167) (Pin 96076 516 2) (Pin 96079 518 390) (Pin 96077 807 373) (Pin 96075 512 688) (Pin 284367 808 66).
Definition bare := Pin 93919 94 719.
Definition conj_gate p a b := drives p 1 (VExprBinOp VBinLAnd (ref a) (ref b)).
Definition cert t :=
  at_pin (active t) 1 /\ at_pin (ok_resp t) 1 /\ at_pin (ok_tag t) 1 /\ at_pin (req_ok t) 1 /\
  at_pin (request t) 32 /\ at_pin (translated t) 32 /\
  conj_gate (direct t) (active t) bare /\
  conj_gate (ok_addr t) (active t) (ok_tag t) /\
  conj_gate (ok_hit t) (req_ok t) (ok_addr t) /\
  conj_gate (success (resp t)) (ok_hit t) (ok_resp t) /\
  drives (address (resp t)) 32 (VExprCond (ref (direct t)) (ref (request t)) (ref (translated t))).
Lemma checked : at_pin bare 1 /\ cert t0 /\ cert t1 /\ cert t2.
Proof. vm_compute. repeat constructor. Qed.
Section Eval.
Variables d st:State.
Hypothesis H : observed d st.
Lemma accepted t : cert t ->
  flag_of st (success (resp t)) = true ->
  word st (id (address (resp t))) =
    if flag_of st bare then word st (id (request t)) else word st (id (translated t)).
Proof.
  intros (A & B & C & D & F & G & X & Y & Z & U & V) S.
  pose proof (StqWrite.flagbit _ _ H (active t) A) as R.
  pose proof (StqWrite.flagbit _ _ H bare (proj1 checked)) as E.
  pose proof (conjunction _ _ H _ _ _ _ _ X R E) as K.
  pose proof (conjunction _ _ H _ _ _ _ _ Y R (StqWrite.flagbit _ _ H (ok_tag t) C)) as P.
  pose proof (conjunction _ _ H _ _ _ _ _ Z (StqWrite.flagbit _ _ H (req_ok t) D) P) as Q.
  pose proof (conjunction _ _ H _ _ _ _ _ U Q (StqWrite.flagbit _ _ H (ok_resp t) B)) as L.
  pose proof (result _ _ H _ _ _ _ U L) as T.
  unfold flag_of,flag in S. rewrite T in S.
  pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ V ltac:(lia) K
    (full _ _ H (request t) 32 ltac:(lia) F) (full _ _ H (translated t) 32 ltac:(lia) G)) as W.
  rewrite (result _ _ H _ _ _ _ V (proj2 W)).
  destruct (flag_of st (active t));[reflexivity|].
  rewrite andb_false_r in S. discriminate.
Qed.
End Eval.
Definition selected st q :=
  let a:=gates q in if flag_of st (h2 a) then Some t2
  else if flag_of st (h1 a) then Some t1 else if flag_of st (h0 a) then Some t0 else None.
Definition result_at st t :=
  if flag_of st bare then word st (id (request t)) else word st (id (translated t)).
Definition transfer st q :=
  match selected st q with
  | Some t => if flag_of st (success (resp t)) then Some (result_at st t mod 2^32) else None
  | None => None
  end.
Theorem exact_reply d st q : observed d st ->
  StqStaTrMux.translated st q = transfer st q.
Proof.
  intro H. unfold StqStaTrMux.translated,transfer.
  assert (E:StqStaTrMux.pick st q = option_map resp (selected st q)).
  { unfold StqStaTrMux.pick,selected. destruct (flag_of st (h2 (gates q))),
    (flag_of st (h1 (gates q))),(flag_of st (h0 (gates q)));reflexivity. }
  rewrite E. destruct (selected st q) as [t|] eqn:Y;[|reflexivity].
  cbn [option_map]. destruct (flag_of st (success (resp t))) eqn:S;[|reflexivity].
  assert (K:cert t).
  { destruct checked as [_ [A [B C]]]. unfold selected in Y.
    destruct (flag_of st (h2 (gates q))), (flag_of st (h1 (gates q))), (flag_of st (h0 (gates q)));
      try discriminate;injection Y as <-;assumption. }
  rewrite (accepted _ _ H _ K S). reflexivity.
Qed.
End StqStaBare.
