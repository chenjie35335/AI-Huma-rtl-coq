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
From Huma Require Import HumaDutModeDut HumaDutModeTrace HumaDutModeRef HumaDutModeEvent
  HumaDutFetchLine HumaDutNpcFetch HumaDutPriority HumaDutLdStep.
Import ModeDut ModeEvent.
From Huma Require Import HumaDutModeStep.
From Huma Require Import HumaDutModePolicy HumaDutModeNextDut HumaDutModeNextRef
  HumaDutTrapRoute.
Module ModeNextTrap.
Import TrapCases TrapPriority RobFlags.
Definition sync_id x := existsb (Z.eqb x) [2;16;32;64;128;2048].
Definition check k p ill flush :=
  let x := select k p ill false flush in
  negb (csr x false false) || sync_id x.
Lemma checked :
  forallb (fun k => forallb (fun p => all (fun ill => all (check (Z.of_nat k) (Z.of_nat p) ill)))
    (seq 0 8)) (seq 0 32) = true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque TrapPriority.select.
Lemma checked_at k p ill flush : 0<=k<32 -> 0<=p<8 ->
  check k p ill flush = true.
Proof.
  intros K P.
  pose proof (proj1 (forallb_forall _ _) checked (Z.to_nat k)
    (proj2 (in_seq 32 0 (Z.to_nat k)) ltac:(lia))) as X.
  pose proof (proj1 (forallb_forall _ _) X (Z.to_nat p)
    (proj2 (in_seq 8 0 (Z.to_nat p)) ltac:(lia))) as Y.
  rewrite !Z2Nat.id in Y by lia. exact (all_apply _ (all_apply _ Y ill) flush).
Qed.
Lemma possible d old : observed d old -> CsrIrq.taken old = false ->
  CsrIrq.synchronous old = true -> TrapAgreement.mismatch old = false ->
  In (word old 89888) [2;16;32;64;128;2048] /\
  (word old 89888 = 2 -> TrapLogic.mode old <> 2).
Proof.
  intros H I S N.
  pose proof (TrapAgreement.agreement d old H) as A.
  rewrite N,(ReadRoute.bit_value _ _ _ _ (TrapRoute.routed d old H)),
    (ReadRoute.bit_value _ _ _ _ (proj2 (CsrIrq.actual d old H))),I,S in A.
  apply (proj1 (Bool.eqb_true_iff _ _)) in A.
  change (csr (word old 89888) (CsrIrq.taken old) (TrapLogic.mode old =? 2) = true) in A.
  rewrite I in A. split.
  - pose proof (checked_at (kind old 0) (pages old) (on old 0 12) (flag old 89879)
      (proj1 (good_tap _ _ H 5 (row 0 0) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)))
      (proj1 (good_tap _ _ H 3 triple ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)))) as T.
    unfold check in T. pose proof (encoded d old H) as E. rewrite I in E. rewrite <- E in T.
    assert (C : csr (word old 89888) false false = true).
    { unfold csr in *. destruct (TrapLogic.mode old =? 2);[|exact A].
      rewrite andb_false_r in A. rewrite !orb_true_iff in A |- *. tauto. }
    rewrite C in T. change (sync_id (word old 89888) = true) in T.
    unfold sync_id in T. apply existsb_exists in T as [x [Y T]]. now apply Z.eqb_eq in T;subst.
  - intros E M. rewrite E,M in A. discriminate.
Qed.

(* The DUT tests M-mode before delegating breakpoints and ecalls.
   Its illegal-instruction and page-fault paths inspect medeleg even in M. *)
Definition code x m :=
  if x =? 2 then (if m =? 0 then 8 else if m =? 1 then 9 else 11)
  else if x =? 16 then 15 else if x =? 32 then 13 else if x =? 64 then 12
  else if x =? 128 then 2 else 3.
Definition bypass x := (x =? 16) || (x =? 32) || (x =? 64) || (x =? 128).
Definition to_s x m mask := ((m <? 3) || bypass x) && fired mask (code x m).
Lemma classification x m mask :
  In x [2;16;32;64;128;2048] -> (x = 2 -> m <> 2) -> 0 <= m < 4 ->
  ModeNextDut.machine x mask m = negb (to_s x m mask).
Proof.
  intros [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]] E M;
    assert (m=0 \/ m=1 \/ m=2 \/ m=3) as [->|[->|[->| ->]]] by lia;
    try solve [exfalso;apply E;reflexivity].
  all: unfold ModeNextDut.machine,to_s,code,bypass;
    cbn [Z.eqb Z.ltb Z.compare Pos.compare Pos.compare_cont Pos.eqb andb orb negb];
    repeat rewrite orb_false_r; try reflexivity.
  all: destruct (fired mask 3); reflexivity.
Qed.
Definition cause old := code (word old 89888) (TrapLogic.mode old).
Definition aligned old st :=
  let m := TrapLogic.mode old in let mask := word old 235492 in
  if m <? 3 then fired mask (cause old) = fired mask (ModeNextRef.cause st)
  else bypass (word old 89888) = true -> fired mask (cause old) = false.
Lemma local_alignment x m mask ref :
  (((m <? 3) || bypass x) && fired mask (code x m) = (m <? 3) && fired mask ref) <->
  (if m <? 3 then fired mask (code x m) = fired mask ref
   else bypass x = true -> fired mask (code x m) = false).
Proof.
  destruct (m <? 3), (bypass x);cbn [andb orb];intuition discriminate.
Qed.
Theorem exact start env snapshots j i :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  CsrIrq.taken old = false -> CsrIrq.synchronous old = true ->
  TrapAgreement.mismatch old = false ->
  (ModePolicy.route old st i <-> aligned old st).
Proof.
  intros L old st I S N.
  destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
  destruct (possible d old H I S N) as [P R].
  pose proof (proj1 (PhysicalPc.get _ _ H 235493 2 848 852 ltac:(vm_compute;auto))) as M.
  pose proof (ModeNextRef.trace _ _ _ _ L) as F. fold old st in F.
  unfold ModePolicy.route. rewrite I,S,F,(ModeNextDut.route d old H I),
    (classification _ _ _ P R M).
  unfold aligned,cause,to_s,ModeNextRef.delegated.
  rewrite <- local_alignment. split;[apply negb_involutive_reverse || idtac|intro X;now rewrite X].
  intro X. apply (f_equal negb) in X. now rewrite !negb_involutive in X.
Qed.
Lemma zero old st : word old 235492 = 0 -> aligned old st.
Proof.
  intro M. unfold aligned, fired. rewrite M.
  unfold bitSlice. rewrite !Z.shiftr_0_l,!Z.land_0_l.
  destruct (TrapLogic.mode old <? 3);auto.
Qed.
End ModeNextTrap.
