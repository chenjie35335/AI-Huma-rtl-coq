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
From Huma Require Import HumaDutGrant HumaDutTransactions HumaDutPc HumaDutModeDut HumaDutCsrCause.
Import Transactions.
From Huma Require Import HumaDutCsrNormalPins.
Import CsrNormalPins.
From Huma Require Import HumaDutCsrNormalRef HumaDutCsrNormalDut.
Module CsrNormal.
(* The only outstanding case for these six fields is a targeted write.
   If exactly one side writes, an idempotent update is sufficient. *)
Definition agree old st i c :=
  let q := word st (pre (cs c)) in
  let a := addr c in
  let data := CsrNormalRef.trim (a =? 0x141) (candidate st (operands c)) in
  if terminal st i && CsrReadonly.write old a then
    if enabled st a then word old 323818 = data else word old 323818 = q
  else if enabled st a then q = data else True.
Definition requirement old st i n f :=
  match CsrNormalPins.lookup n with
  | Some c => (possible st i \/ drives_csr old st i = true) -> agree old st i c
  | None => transition st i f
  end.
Lemma aligned j c f :
  registered j = Some f -> CsrNormalPins.lookup j = Some c ->
  cs c = f /\ Bus.width (bus f) = 32.
Proof.
  repeat first [discriminate|destruct j].
  all: intros E T; inversion E;inversion T;subst;split;reflexivity.
Qed.
Lemma selectors d st old :
  observed d st -> PhysicalGuard.active st ->
  CsrIrq.arbitration old st -> LdEnable.trap old = false ->
  flag st 208728 = false /\ flag st 99521 = false.
Proof.
  intros H A [I S] T. unfold LdEnable.trap in T. apply orb_false_iff in T as [X Y].
  rewrite (Interrupt.selected d st H A),<-I,<-(S X). now split.
Qed.
Lemma resolved start env snapshots k c :
  DutTrace.legal start env snapshots (S k) ->
  let old := fst (snapshots k) in let st := fst (snapshots (S k)) in
  let i := Slots.slot (env (S k)) in
  PhysicalGuard.active st ->
  ((possible st i \/ drives_csr old st i = true) -> agree old st i c) ->
  agree old st i c.
Proof.
  intros L old st i A U.
  destruct (Transactions.classify st i) as [P|P];[exact (U (or_introl P))|].
  destruct (drives_csr old st i) eqn:W; [exact (U (or_intror eq_refl))|].
  destruct (DutEdge.at_edge _ _ _ _ L) as [p [H _]].
  unfold agree,CsrReadonly.write.
  rewrite (BankRead.off st _ (BankRead.quiet_fetch _ _ _ _ L A P)),andb_assoc,
    (BankRead.grant_value p old H),(Grant.grant p old H).
  unfold drives_csr in W. rewrite W. exact I.
Qed.
Theorem reduce start env snapshots k n f :
  DutTrace.legal start env snapshots (S k) ->
  let old := fst (snapshots k) in let st := fst (snapshots (S k)) in
  let i := Slots.slot (env (S k)) in
  PhysicalGuard.active st -> CsrIrq.arbitration old st -> LdEnable.trap old = false ->
  registered n = Some f -> requirement old st i n f -> transition st i f.
Proof.
  intros L old st i A C T R U. unfold requirement in U.
  destruct (CsrNormalPins.lookup n) as [c|] eqn:B;[|exact U].
  pose proof (resolved _ _ _ _ c L A U) as W. fold old st i in W.
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (DutEdge.at_edge _ _ _ _ L) as [p [P V]].
  destruct (aligned _ _ _ R B) as [<- S].
  apply (BankStep.transfer d st i _ n H (validated _ _ R) S).
  pose proof (CsrNormalDut.captured _ _ B p old st P V T) as Z0.
  assert (Y : sampled st i (cs c) = value_of st c).
  { unfold sampled,value_of,agree in W |- *. rewrite Z0.
    destruct (terminal st i), (CsrReadonly.write old (addr c)), (enabled st (addr c));
      first [reflexivity|exact W]. }
  rewrite Y. destruct (selectors d st old H A C T) as [I0 F].
  destruct (CsrNormalPins.references _ _ B d st H A I0 F) as [X Q]. split;[exact X|].
  destruct (validated _ _ R) as (_ & _ & _ & _ & _ & r & m & J).
  rewrite S in J. rewrite <- (proj1 (typed d st H _ _ _ _ J)). exact Q.
Qed.
End CsrNormal.
