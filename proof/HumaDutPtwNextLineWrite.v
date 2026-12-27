From Coq Require Import btauto.Btauto.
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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutReadRoute HumaDutArbBus HumaDutReadTree.
From Huma Require Import HumaDutCapture HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextLine.
From Huma Require Import HumaDutPtwNextLineCheck.
From Huma Require Import HumaDutPtwNextLineCheck0 HumaDutPtwNextLineCheck1 HumaDutPtwNextLineCheck2
  HumaDutPtwNextLineCheck3 HumaDutPtwNextLineRead HumaDutPtwNextOneHot HumaDutPtwNextLayout
  HumaDutPtwNextRows HumaDutPtwNextCache HumaDutPtwNextThreshold HumaDutPtwNextTranslated HumaDutCsrIrq.
From Huma Require Import HumaDutPtwNextLineHit HumaDutPtwNextLineArray HumaDutStqWrite
  HumaDutWalkNextBarePhase HumaDutPtwNextLineMask.
From Huma Require Import HumaDutEdge.
From Huma Require Import HumaDutPtwNextLineLayout HumaDutPtwNextLineSource HumaDutPtwNextLineRefill
  HumaDutPtwNextWrite HumaDutPtwNextArray HumaDutPtwNextMask HumaDutPtwNextRecent HumaDutPtwNextPpn
  HumaDutMatchDiagTrace HumaDutMatchFtqEdge HumaDutPrfEdge HumaDutStq HumaDutPtwNextRefill.
Module PtwLineWrite.
Import ArbBus PtwLine PtwLineArray StqWrite.
Definition write st q:=enabled st && (q=?PtwLineMask.tail st).
Lemma mask_bit t q i : 0<=t<64 -> 0<=q<64 -> 0<=i<60 ->
  Z.testbit (Z.shiftl (Z.ones 60) (PtwLineMask.start t)) (i+PtwLineMask.start q) = (q =? t).
Proof.
  intros T Q I. unfold PtwLineMask.start. destruct (q =? t) eqn:B.
  - apply Z.eqb_eq in B. rewrite Z.shiftl_spec,Z.ones_spec_low by lia. reflexivity.
  - apply Z.eqb_neq in B. destruct (Z_lt_ge_dec q t).
    + rewrite Z.shiftl_spec,Z.ones_spec_high by lia. reflexivity.
    + rewrite Z.shiftl_spec_low by lia. reflexivity.
Qed.
Lemma slice d st n i :
  observed d st -> (n<64)%nat -> 0<=i<29 ->
  cut (data st) (pos n+i) 1 =
    if write st (Z.of_nat n) then cut (val st fan) (pos n+i) 1 else cut (val st entries) (pos n+i) 1.
Proof.
  intros H Q I. destruct (PtwLineMask.shape _ _ H) as [T M].
  assert (W:0<=pos n /\ pos n+60<=3840) by (unfold pos;lia).
  unfold data,write. destruct (enabled st);[|reflexivity]. cbn [andb].
  assert (K:forall j,0<=j<1 -> Z.testbit (PtwLineMask.mask st) (j+(pos n+i))=(Z.of_nat n=?PtwLineMask.tail st)).
  { intros j J. rewrite M. replace (j+(pos n+i)) with (j+i+PtwLineMask.start (Z.of_nat n))
      by (unfold pos,PtwLineMask.start;lia). apply mask_bit;lia. }
  destruct (Z.of_nat n =? PtwLineMask.tail st) eqn:G;
    apply Z.bits_inj;intro j;unfold cut;rewrite !MatchDiagTrace.slice_bits by lia;
    destruct ((j <? 0) || (1 <=? j)) eqn:E;[reflexivity| |reflexivity|];
    rewrite orb_false_iff,Z.ltb_ge,Z.leb_gt in E;unfold updated;
    rewrite Z.lor_spec,!Z.land_spec,MatchFtqEdge.invert_bit by lia;
    rewrite (K j ltac:(lia));cbn [andb orb negb];now rewrite ?orb_false_r.
Qed.
Theorem step start env snaps j n :
  DutTrace.legal start env snaps (S j) -> (n<64)%nat ->
  let st:=fst (snaps j) in
  PtwLineRead.content (fst (snaps (S j))) n =
    if write st (Z.of_nat n) then PtwLineRefill.response st else PtwLineRead.content st n.
Proof.
  intros L N st. destruct (Stq.on_trace _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H U]].
  destruct (Frame.at_edge _ _ _ _ L) as [a A].
  pose proof (PtwLine.fields_ok _ (PtwLineLayout.slots n N)) as B.
  apply (PtwPpn.equal _ _ 29 ltac:(lia)).
  - exact (proj1 (evaluate _ _ _ A B)).
  - destruct (write st (Z.of_nat n));[|exact (proj1 (evaluate _ _ _ H B))].
    exact (proj1 (evaluate d st PtwTranslated.request H ltac:(vm_compute;repeat constructor;discriminate))).
  - intros i I. rewrite (PtwLineLayout.edge _ _ _ _ _ _ L N I). fold st.
    rewrite (bus_value d st H),(slice d st _ i H N I).
    destruct (write st (Z.of_nat n)).
    + rewrite (PtwLineLayout.forward d st n i H N I).
      exact (PtwLineSource.allow _ _ H U _ I).
    + exact (PtwLineLayout.held _ _ _ _ H N I).
Qed.
End PtwLineWrite.
