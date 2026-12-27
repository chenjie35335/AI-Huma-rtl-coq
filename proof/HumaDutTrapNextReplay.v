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
From Huma Require Import HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrEvent
  HumaDutCsrSlots0 HumaDutCsrExact HumaDutCsrAlias HumaDutCsrReadonly
  HumaDutCsrWrite HumaDutCsrIrq HumaDutCsrStep HumaDutEdge.
Import CsrRoute PhysicalEvent.
From Huma Require Import HumaDutCsr HumaDutCsrCommands HumaDutLoadCore HumaDutLoadDecode
  HumaDutCsrSlots1 HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4.
Import LoadLogic CsrCommands.
From Huma Require Import HumaDutBankRef HumaDutBankPins HumaDutEdgeRetire.
Import BankRef BankPins CsrWrite.
From Huma Require Import HumaDutBankDut HumaDutCsrPrecise HumaCsrBank HumaCsr.
Import PhysicalCsr.
Local Open Scope Z_scope.
From Huma Require Import HumaDutBankStep HumaDutCsrRead HumaDutCsrPins HumaDutLoadHistory
  HumaDutLoadFetch HumaDutRobFlags HumaDutReadRoute.
From Huma Require HumaEmbed.
From Huma Require Import HumaDutBankRead HumaDutTrapLogic HumaDutTrapAgreement HumaDutTrapPriority
  HumaDutTrapCases HumaDutLdEnable HumaDutInterrupt HumaDutRetire.
From Huma Require Import HumaDutPc HumaDutInput HumaDutSeqDecode.
From Huma Require Import HumaDutModeDut.
Import ModeDut.
From Huma Require Import HumaDutModeTrace.
From Huma Require Import HumaDutStatusBits HumaDutStatusData HumaDutStatusGate.
From Huma Require Import HumaDutArbMerge HumaDutWbBase.
From Huma Require Import HumaDutTrapNext HumaDutCsrNormalInject.
From Huma Require Import HumaCsrChecker HumaDutIrqEnabled.
From Huma Require Import HumaDutTrapNextWrite.
Module TrapNextReplay.
Import TrapNext TrapNextWrite StatusBits StatusData StatusGate.
Local Open Scope Z_scope.
(* Track the reserved encoding using only CSR commands and trap/xRET controls.
   Earlier writes cease to matter as soon as the corresponding field is replaced. *)
Definition reserved x := Z.testbit x 12 && negb (Z.testbit x 11).
Definition save_m old := flag old 57020.
Definition save_s old := flag old 57029.
Definition ret_m old := TrapLogic.selected old 2.
Definition ret_s old := TrapLogic.selected old 3.
Definition advance old (pr pp : bool) :=
  if flag old 2 then
    (if save_m old || save_s old then false
     else if ret_m old then pp else if ret_s old then false else pr,
     if CsrReadonly.write old 0x300 then reserved (word old 323818)
     else if CsrReadonly.write old 0x100 then pp
     else if save_m old then pr else if save_s old then pp
     else if ret_m old then false else pp)
  else (false,false).
Definition state old := (TrapLogic.mode old =? 2, reserved (word old 235490)).
Fixpoint replay (s:nat -> IFF) j :=
  match j with
  | O => (false,false)
  | S k => advance (fst (s k)) (fst (replay s k)) (snd (replay s k))
  end.
Lemma machine_code x m a b : 0<=m<4 ->
  reserved (machine x m a b) = (m =? 2).
Proof.
  intro R. unfold reserved.
  assert (Y:forall i, i=11 \/ i=12 -> Z.testbit (machine x m a b) i = Z.testbit m (i-11)).
  { intros i [->| ->];unfold machine;status_bit. }
  rewrite (Y 12 ltac:(auto)), (Y 11 ltac:(auto)).
  assert (m=0 \/ m=1 \/ m=2 \/ m=3) as [->|[->|[->| ->]]] by lia;reflexivity.
Qed.
Lemma supervisor_code x m a b :
  reserved (supervisor x m a b) = reserved x.
Proof.
  unfold reserved.
  assert (Y:forall i, i=11 \/ i=12 -> Z.testbit (supervisor x m a b) i = Z.testbit x i).
  { intros i [->| ->];unfold supervisor;status_bit. }
  rewrite (Y 12 ltac:(auto)), (Y 11 ltac:(auto));reflexivity.
Qed.
Lemma merged_code m x y :
  reserved (merge m x y) = reserved (if m then y else x).
Proof.
  unfold reserved,merge,band. rewrite !Z.lor_spec, !Z.land_spec, !Z.mod_pow2_bits_low by lia.
  destruct m;cbn [mask_val]; destruct (Z.testbit x 12),(Z.testbit x 11),
    (Z.testbit y 12),(Z.testbit y 11);reflexivity.
Qed.
Section Circuit.
Variables d old:State.
Hypothesis H:observed d old.
Local Notation G := (good d old 32).
Definition trap_word :=
  let x := word old 235490 in let m := word old 235493 in
  if save_m old then dut false x m else if save_s old then dut true x m
  else if ret_m old then machine x 0 1 (field x 7 1)
  else if ret_s old then supervisor x 0 1 (field x 5 1) else x.
Definition falls := save_m old || save_s old || ret_m old || ret_s old.
Lemma trap_value :
  PhysicalGuard.read d old 57123 falls /\
  G (node 57131) (if falls then trap_word else 0).
Proof.
  pose proof (tap_bit _ _ H 57020 343 16 ltac:(vm_compute;auto)) as F.
  pose proof (tap_bit _ _ H 57029 339 166 ltac:(vm_compute;auto)) as K.
  pose proof (ReadRoute.bit_value _ _ _ _ (gate_or d old H 57100 346 62 57020 57029 _ _
    ltac:(vm_compute;reflexivity) F K)) as T.
  destruct (ModeDut.controls d old H) as [S [U V]].
  rewrite T in U,V.
  pose proof (gate_or d old H 57121 352 191 57020 57099 _ _ ltac:(vm_compute;reflexivity) F S) as P.
  pose proof (gate_or d old H 57123 356 162 57122 57105 _ _ ltac:(vm_compute;reflexivity)
    (gate_or d old H 57122 355 274 57121 57101 _ _ ltac:(vm_compute;reflexivity) P U) V) as R.
  pose proof (gated _ _ H 57124 346 63 57020 msave _ _ ltac:(vm_compute;reflexivity) F (ms _ _ H)) as A.
  pose proof (gated _ _ H 57126 352 192 57099 ssave _ _ ltac:(vm_compute;reflexivity) S (ss _ _ H)) as B.
  pose proof (gated _ _ H 57128 355 275 57101 mrestore _ _ ltac:(vm_compute;reflexivity) U (mr _ _ H)) as C.
  pose proof (gated _ _ H 57130 356 163 57105 srestore _ _ ltac:(vm_compute;reflexivity) V (sr _ _ H)) as D.
  pose proof (combine d old H 57127 355 270 (node 57124) (node 57126) _ _
    ltac:(vm_compute;reflexivity) A B) as J.
  pose proof (combine d old H 57129 356 161 (node 57127) (node 57128) _ _
    ltac:(vm_compute;reflexivity) J C) as N.
  pose proof (combine d old H 57131 357 306 (node 57129) (node 57130) _ _
    ltac:(vm_compute;reflexivity) N D) as Y.
  unfold falls,trap_word,save_m,save_s,ret_m,ret_s.
  destruct (flag old 57020),(flag old 57029),(TrapLogic.selected old 2),(TrapLogic.selected old 3);
    cbn [andb negb orb] in Y;rewrite ?Z.lor_0_r,?Z.lor_0_l in Y;split;first [exact R|exact Y].
Qed.
Definition next_pp :=
  if CsrReadonly.write old 0x300 then reserved (word old 323818)
  else if CsrReadonly.write old 0x100 then reserved (word old 235490)
  else if save_m old then TrapLogic.mode old =? 2
  else if save_s old then reserved (word old 235490)
  else if ret_m old then false else reserved (word old 235490).
Lemma decoded : flag old 57375 = true ->
  reserved (word old 57382) = next_pp.
Proof.
  intro E.
  pose proof (CsrNormalInject.gate d old H 57281 239 57280 942 0x300
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as A.
  pose proof (CsrNormalInject.gate d old H 57304 250 57303 953 0x100
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as C.
  pose proof (ReadRoute.bit_value _ _ _ _ (gate_or d old H 57375 309 62 57281 57304 _ _
    ltac:(vm_compute;reflexivity) A C)) as F.
  rewrite E in F.
  assert (R : CsrReadonly.write old 0x100 = negb (CsrReadonly.write old 0x300)).
  { destruct (CsrReadonly.write old 0x300) eqn:T;[|symmetry;exact F].
    unfold CsrReadonly.write in *. apply andb_true_iff in T as [_ T]. apply Z.eqb_eq in T.
    rewrite T;apply andb_false_r. }
  rewrite R in C. rewrite (merged d old H _ A C),merged_code. unfold next_pp. rewrite R.
  destruct (CsrReadonly.write old 0x300);reflexivity.
Qed.
Lemma automatic : flag old 57375 = false -> reserved trap_word = next_pp.
Proof.
  intro E.
  pose proof (CsrNormalInject.gate d old H 57281 239 57280 942 0x300
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as A.
  pose proof (CsrNormalInject.gate d old H 57304 250 57303 953 0x100
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as C.
  pose proof (ReadRoute.bit_value _ _ _ _ (gate_or d old H 57375 309 62 57281 57304 _ _
    ltac:(vm_compute;reflexivity) A C)) as F.
  rewrite E in F. symmetry in F. apply orb_false_iff in F as [P Q].
  unfold next_pp,trap_word. rewrite P,Q.
  pose proof (proj1 (PhysicalPc.get _ _ H 235493 2 848 852 ltac:(vm_compute;auto))) as R.
  destruct (save_m old);[apply machine_code;exact R|].
  destruct (save_s old);[apply supervisor_code|].
  destruct (ret_m old);[exact (machine_code _ 0 _ _ ltac:(lia))|].
  destruct (ret_s old);[apply supervisor_code|reflexivity].
Qed.
Lemma automatic_hold : falls=false -> trap_word = word old 235490.
Proof.
  unfold falls,trap_word. destruct (save_m old),(save_s old),(ret_m old),(ret_s old);congruence || discriminate.
Qed.
Lemma status_next :
  reserved (word old 323629) = next_pp.
Proof.
  destruct trap_value as [T X].
  pose proof (PhysicalPc.get d old H 235490 32 848 849 ltac:(vm_compute;auto)) as Q.
  pose proof (tap_bit d old H 57375 309 62 ltac:(vm_compute;auto)) as C.
  pose proof (gate_or d old H 57383 357 305 57123 57375 _ _ ltac:(vm_compute;reflexivity) T C) as A.
  pose proof (LoadLogic.mux d old H 323634 358 135 32 57123 (node 57131) (node 235490)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) T X Q) as M.
  pose proof (LoadLogic.mux d old H 323633 359 94 32 57375 (node 57382) (node 323634)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) C
    (PhysicalPc.get _ _ H 57382 32 325 175 ltac:(vm_compute;auto)) M) as N.
  pose proof (LoadLogic.mux d old H 323629 360 94 32 57383 (node 323633) (node 235490)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) A N Q) as R.
  rewrite (CsrWrite.same _ _ _ _ R).
  destruct (flag old 57375) eqn:F.
  - rewrite orb_true_r. exact (decoded F).
  - rewrite <- (automatic F). destruct falls eqn:L;[reflexivity|now rewrite (automatic_hold L)].
Qed.
Lemma status_reset b z : PhysicalGuard.read d old 2 b -> G (node 379610) z ->
  reserved (word old 323632) = b && next_pp.
Proof.
  intros R Z.
  pose proof (PhysicalPc.get d old H 323629 32 360 94 ltac:(vm_compute;auto)) as X.
  pose proof (LoadLogic.mux d old H 323630 360 461 32 2 (node 323629) (node 379610)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) R X Z) as M.
  assert (O:G (RV.lit 32 0) 0) by (split;[lia|reflexivity]).
  pose proof (LoadLogic.mux d old H 323632 365 127 32 2 (node 323630) (RV.lit 32 0)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) R M O) as N.
  rewrite (CsrWrite.same _ _ _ _ N). destruct b;[exact status_next|reflexivity].
Qed.
Lemma mpp_code :
  (pick old 2 mpp =? 2) = reserved (word old 235490).
Proof.
  pose proof (proj1 (good_tap d old H 2 mpp ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate))) as M.
  pose proof (field_bit (word old 235490) 11 2 1 ltac:(lia) ltac:(lia)) as A.
  pose proof (field_bit (word old 235490) 11 2 0 ltac:(lia) ltac:(lia)) as B.
  change (Z.testbit (pick old 2 mpp) 1 = Z.testbit (word old 235490) 12) in A.
  change (Z.testbit (pick old 2 mpp) 0 = Z.testbit (word old 235490) 11) in B.
  unfold reserved. rewrite <- A, <- B.
  assert (pick old 2 mpp=0 \/ pick old 2 mpp=1 \/ pick old 2 mpp=2 \/ pick old 2 mpp=3)
    as [->|[->|[->| ->]]] by lia;reflexivity.
Qed.
Lemma privilege_next :
  (next_mode old =? 2) =
   (if save_m old || save_s old then false else if ret_m old then reserved (word old 235490)
    else if ret_s old then false else TrapLogic.mode old =? 2).
Proof.
  unfold next_mode,save_m,save_s,ret_m,ret_s.
  destruct (flag old 57020),(flag old 57029);try reflexivity.
  destruct (TrapLogic.selected old 2);[exact mpp_code|].
  destruct (TrapLogic.selected old 3);[|reflexivity].
  pose proof (proj1 (good_tap d old H 1 spp ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate))).
  apply Z.eqb_neq;lia.
Qed.
End Circuit.
Lemma step start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  state st = advance old (fst (state old)) (snd (state old)).
Proof.
  intros L old st.
  destruct (DutEdge.at_edge _ _ _ _ L) as [p [P U]].
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [I D]]].
  assert (T : row_at inputs 7 1264 = Some (RV.Eqn 379610 32 false None (RV.resize 32 (RV.lit 1 0))))
    by (vm_compute;reflexivity).
  destruct (D _ _ _ T) as [v [Y V]].
  assert (X : good d old 32 (node 379610) v) by exact (conj Y (eq_trans (I _ _ _ T) V)).
  destruct (D _ _ _ Retire.reset_row) as [z [B Z]].
  change (0<=z<2) in B. change (sfind 2 (env j) = value 1 z) in Z.
  assert (R : rd d old 2 = value 1 z) by exact (eq_trans (I _ _ _ Retire.reset_row) Z).
  assert (E : exists b, z=Z.b2z b).
  { assert (z=0 \/ z=1) as [->| ->] by lia;[exists false|exists true];reflexivity. }
  destruct E as [b ->].
  pose proof (EdgeRetire.capture p old st 235490 32 323632 848 849 365 127 P U
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)) as C.
  assert (J:word st 235490 = word old 323632) by (unfold word;now rewrite C).
  pose proof (privilege_step _ _ _ _ L) as Q. fold old st in Q.
  unfold state,advance. rewrite J,Q,(ReadRoute.bit_value d old 2 b R),(status_reset d old H b v R X).
  destruct b;[rewrite (privilege_next d old H);reflexivity|reflexivity].
Qed.
Lemma first_reset start env snapshots : DutTrace.legal start env snapshots O ->
  flag (fst (snapshots O)) 2 = false.
Proof.
  intro L. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [A D]]].
  destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & R & _).
  exact (ReadRoute.bit_value d _ 2 false (eq_trans (A _ _ _ Retire.reset_row) (proj2 R))).
Qed.
Theorem reconstruction start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  state (fst (snapshots (S j))) = replay snapshots (S j).
Proof.
  induction j as [|j IH];intro L;rewrite (step _ _ _ _ L).
  - cbn [replay]. unfold advance. rewrite (first_reset _ _ _ (DutEdge.previous _ _ _ _ L)). reflexivity.
  - rewrite (IH (DutEdge.previous _ _ _ _ L)). reflexivity.
Qed.
Definition failure (s:nat -> IFF) j :=
  let st := fst (s j) in
  xret_fault st ||
    (negb (CsrIrq.taken st) && flag st 89879 && (RobFlags.kind st 0 =? 9) && fst (replay s j)).
Lemma rearrange a b c d : a && ((b && c) || d) = (a && d) || (a && b && c).
Proof. destruct a,b,c,d;reflexivity. Qed.
Theorem diagnostic start env snapshots j :
  DutTrace.legal start env snapshots j ->
  DutTrace.guarded (fst (snapshots j)) (nth 113 assert_ports (0,0)) <->
    (DutTrace.signal (env j) reset_n_id 1 1 -> failure snapshots j = false).
Proof.
  intro L. rewrite (TrapAgreement.on_trace _ _ _ _ L).
  destruct j as [|j].
  - destruct L as (m & ins & outs & rows & M & I & O & V & B & X & A).
    split;intros _ R;discriminate (Retire.unique _ _ _ _ _ R X).
  - unfold failure,xret_fault,TrapAgreement.mismatch,TrapCases.conflict.
    rewrite <- (reconstruction _ _ _ _ L). cbn [state fst].
    now rewrite rearrange.
Qed.
End TrapNextReplay.
