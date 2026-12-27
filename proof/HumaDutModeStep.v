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
Module ModeStep.
Definition route old st i :=
  if CsrIrq.taken old then flag old 57020 = negb (ModeRef.delegate st)
  else if CsrIrq.synchronous old then flag old 57020 = negb (flag st 66481)
  else let x := FetchLine.instruction old i in
    mret old = ((0x30200073 =? x) && flag st 74209) /\
    sret old = ((0x10200073 =? x) && negb (flag st 73420)).
Definition event old :=
  if LdEnable.trap old then EnterMode (flag old 57020) true
  else ReturnMode (mret old) (sret old) (Z.to_N (word old 235490)).
Lemma event_value d old : observed d old ->
  Z.of_N (spec_post (Z.to_N (TrapLogic.mode old)) (event old)) = next old.
Proof.
  intro H. unfold event,next. destruct (LdEnable.trap old).
  - destruct (flag old 57020);reflexivity.
  - pose proof (proj1 (PhysicalPc.get _ _ H 235490 32 848 849 ltac:(vm_compute;auto))) as N.
    cbn [spec_post]. destruct (mret old).
    + rewrite N2Z.inj_land,N2Z.inj_shiftr,Z2N.id by lia. reflexivity.
    + destruct (sret old).
      * rewrite N2Z.inj_land,N2Z.inj_shiftr,Z2N.id by lia. reflexivity.
      * apply Z2N.id. exact (proj1 (proj1 (PhysicalPc.get _ _ H 235493 2 848 852 ltac:(vm_compute;auto)))).
Qed.
Lemma reference start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let i := Slots.slot (env (S j)) in
  PhysicalGuard.active st -> CsrIrq.arbitration old st -> route old st i ->
  DutTrace.signal st 100464 2 (next old).
Proof.
  intros L old st i A [D S] R. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (ModeRef.decode d st H A) as X.
  pose proof (LdStep.irq d st H A) as Q. rewrite <- D in Q.
  unfold ModeRef.result in X. rewrite Q in X. unfold route in R. unfold next,LdEnable.trap.
  destruct (CsrIrq.taken old).
  - rewrite R. destruct (ModeRef.delegate st);exact X.
  - rewrite <- (S eq_refl) in X. destruct (CsrIrq.synchronous old) eqn:T.
    + rewrite R. destruct (flag st 66481);exact X.
    + assert (N : flag st 99521 = false) by exact (eq_sym (S eq_refl)).
      pose proof (NpcFetch.normal_fetch d st H A
        (LdStep.zero d st H 208728 160 14 ltac:(vm_compute;auto) Q)
        (LdStep.zero d st H 99521 831 429 ltac:(vm_compute;auto) N)) as F.
      assert (OK : flag st 209125 = true) by (unfold flag;now rewrite F).
      pose proof (LoadFetch.fetch _ _ _ _ L A) as V. fold st i in V.
      unfold LoadDecode.accepted in V. rewrite Q,OK in V.
      pose proof (FetchLine.previous _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L))) as W.
      fold st old in W. rewrite W in V.
      destruct (ModeTrace.captured _ _ _ _ L) as [U [_ Z]]. fold st old in U,Z.
      rewrite OK,V in X. cbn [orb negb andb] in X |- *.
      unfold ModeRef.restore,ModeRef.return_m,ModeRef.return_s in X.
      cbn [pick offset key] in X. rewrite U,Z, <- (proj1 R), <- (proj2 R) in X.
      exact X.
Qed.
Theorem transition27 start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let i := Slots.slot (env (S j)) in
  PhysicalGuard.active st -> CsrIrq.arbitration old st ->
  TrapAgreement.mismatch old = false -> route old st i -> transition st i bank27.
Proof.
  intros L old st i A C B R. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
  pose proof (reference _ _ _ _ L A C R) as X. fold st old in X.
  destruct (ModeTrace.captured _ _ _ _ L) as [U [V _]]. fold st old in U,V.
  rewrite (dispatch d old H B) in V.
  pose proof (proj1 (PhysicalPc.get _ _ H 235493 2 848 852 ltac:(vm_compute;auto))) as N.
  change (0<=TrapLogic.mode old<4) in N.
  exists (Z.to_N (TrapLogic.mode old)).
  destruct (terminal st i) eqn:T.
  - exists (event old). split;[rewrite Z2N.id by lia;exact U|].
    assert (G : admissible (event old)) by (unfold event;destruct (LdEnable.trap old);exact I).
    split;[exact G|]. rewrite (field_step _ _ G), (event_value d old H). exact (conj V X).
  - exists Hold. split;[rewrite Z2N.id by lia;exact U|]. split;[exact I|].
    split;[reflexivity|]. cbn [spec_post]. rewrite Z2N.id by lia.
    assert (F : flag old 89879 = false).
    { destruct (flag old 89879) eqn:Y;[|reflexivity].
      pose proof (ModeEvent.last _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L)) Y) as K.
      fold st in K. congruence. }
    assert (Q : LdEnable.trap old = false).
    { destruct (LdEnable.trap old) eqn:Y;[rewrite (flush d old H Y) in F;discriminate F|reflexivity]. }
    unfold next,mret,sret in X. rewrite Q,F in X. exact X.
Qed.
End ModeStep.
