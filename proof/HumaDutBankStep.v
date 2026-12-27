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
Module BankStep.

(* Only transactions directed at the field can create an obligation.
   If just one side writes it may still leave the register unchanged. *)
Definition agree old st i c :=
  let q := word st (pre (cs c)) in
  let a := addr c in
  if terminal st i && CsrReadonly.write old a then
    if enabled st a then dut_value old c = candidate st (operands c)
    else dut_value old c = q
  else if enabled st a then q = candidate st (operands c) else True.
Definition updates old st i :=
  forall j f, registered j = Some f -> spec f <> pre f ->
  match BankPins.lookup j with
  | Some c => agree old st i c
  | None => transition st i f
  end.
Definition contract old st i :=
  CsrIrq.arbitration old st /\ CsrExact.compatible st /\
  (terminal st i = true -> CsrWrite.hold old) /\ updates old st i.

Lemma full_write q y :
  (q < 2^32)%N -> (y < 2^32)%N ->
  merge q (N.ones 32) y = y.
Proof.
  intros X Y. unfold merge. rewrite N.land_ones,N.mod_small by exact Y.
  assert (Q : N.land q (N.ones 32) = q) by (rewrite N.land_ones;now apply N.mod_small).
  assert (Z0 : N.ldiff q (N.ones 32) = 0%N).
  { apply N.bits_inj. intro b. pose proof (f_equal (fun z => N.testbit z b) Q) as B.
    cbn beta in B. rewrite N.land_spec in B. rewrite N.ldiff_spec,N.bits_0.
    destruct (N.testbit q b),(N.testbit (N.ones 32) b);try discriminate;reflexivity. }
  now rewrite Z0,N.lor_0_l.
Qed.
(* Represent an observed 32-bit transfer by a full-word write. The
   per-CSR masking occurs before the final write bus comparison. *)
Lemma transfer d st i c j :
  observed d st -> wiring j c -> Bus.width (bus c) = 32 ->
  DutTrace.signal st (spec c) 32 (sampled st i c) -> transition st i c.
Proof.
  intros H W T D.
  destruct W as (_ & _ & _ & Q & _). rewrite T in Q.
  pose proof (proj1 (read_word _ _ H _ _ Q)) as P.
  unfold sampled in D. unfold transition. rewrite T.
  exists (Z.to_N (word st (pre c))).
  destruct (terminal st i) eqn:E.
  - pose proof (proj1 D) as Y.
    exists (Modify Write (N.ones 32) (N.ones 32) (Z.to_N (word st (post c)))).
    split; [lia|]. assert (A : admissible (Modify Write (N.ones 32) (N.ones 32)
      (Z.to_N (word st (post c))))) by (apply N.land_diag).
    split; [exact A|]. rewrite (field_step _ _ A).
    cbn [spec_post masked_effect]. rewrite full_write by lia.
    rewrite Z2N.id by lia. now split.
  - exists Hold. split;[lia|]. split;[exact I|]. split;[reflexivity|].
    cbn [spec_post]. rewrite Z2N.id by lia. exact D.
Qed.
Lemma aligned j c f :
  registered j = Some f -> BankPins.lookup j = Some c -> cs c = f /\ Bus.width (bus f) = 32.
Proof.
  repeat first [discriminate|destruct j].
  all: intros E T; inversion E;inversion T;subst;split;reflexivity.
Qed.
Theorem transition_at start env snapshots k j c f i :
  DutTrace.legal start env snapshots (S k) ->
  let old := fst (snapshots k) in let st := fst (snapshots (S k)) in
  PhysicalGuard.active st -> registered j = Some f -> BankPins.lookup j = Some c ->
  agree old st i c -> transition st i f.
Proof.
  intros L old st A R B U. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (DutEdge.at_edge _ _ _ _ L) as [p [P V]].
  destruct (aligned _ _ _ R B) as [<- T].
  apply (transfer d st i _ j H (validated _ _ R) T).
  pose proof (BankDut.captured _ _ B p old st P V) as Z0.
  assert (Y : sampled st i (cs c) = spec_value st c).
  { unfold sampled,spec_value,agree in *. rewrite Z0.
    destruct (terminal st i), (CsrReadonly.write old (addr c)), (enabled st (addr c));
      first [reflexivity|exact U]. }
  rewrite Y. destruct (references _ _ B d st H A) as [X Q]. split;[exact X|].
  destruct (validated _ _ R) as (_ & _ & _ & _ & _ & r & n & J).
  rewrite T in J. rewrite <- (proj1 (typed d st H _ _ _ _ J)). exact Q.
Qed.
Theorem reduce start env snapshots k i :
  DutTrace.legal start env snapshots (S k) ->
  let old := fst (snapshots k) in let st := fst (snapshots (S k)) in
  PhysicalGuard.active st -> contract old st i -> CsrPrecise.contract old st i.
Proof.
  intros L old st A (I & E & W & X).
  refine (conj I (conj E (conj W _))). intros j f R N.
  specialize (X j f R N). destruct (BankPins.lookup j) as [c|] eqn:B;[|exact X].
  exact (transition_at _ _ _ _ _ _ _ _ L A R B X).
Qed.
End BankStep.
