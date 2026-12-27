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
From Huma Require Import HumaDutPtwNextEdge.
Import PtwEdge.
From Huma Require Import HumaDutPtwNextLevel HumaDutPtwNextReg.
From Huma Require Import HumaDutPtwNextVpn.
From Huma Require Import HumaDutPtwNextAddress.
Import PtwAddress.
From Huma Require Import HumaDutPtwNextHit.
Import PtwHit.
From Huma Require Import HumaDutPtwNextState.
Import PtwState.
From Huma Require Import HumaDutPtwNextFsm HumaDutPtwNextRoute.
Import PtwFsm PtwRoute PtwVpn.
From Huma Require Import HumaDutPtwNextPacket.
Import PtwPacket.
From Huma Require Import HumaDutPtwNextClient.
Import PtwClient.
From Huma Require Import HumaDutPtwNextSave HumaDutReadTree.
Import PtwSave.
From Huma Require Import HumaDutPtwNextPublish HumaDutPtwNextHistory HumaDutPtwNextPair.
Import PtwPublish PtwHistory PtwPair.
From Huma Require Import HumaDutPtwNextResponse.
Import PtwResponse.
From Huma Require Import HumaDutPtwNextValid HumaDutPtwNextKeep HumaDutPtwNextAligned.
From Huma Require Import HumaDutPtwNextCache.
Import PtwCache.
From Huma Require Import HumaDutPtwNextWays HumaDutPtwNextArray HumaDutPtwNextMask
  HumaDutCapture HumaDutArbBus HumaDutStqWrite.
Import PtwWays PtwArray.
From Huma Require Import HumaDutPtwNextLayout HumaDutMatchDiagTrace HumaDutMatchFtqEdge.
Import PtwLayout StqWrite.
Module PtwWrite.
Definition write st q := PtwArray.enabled st && (PtwCache.idx q =? PtwMask.tail st).
Lemma mask_bit t q i : 0<=t<64 -> 0<=q<64 -> 0<=i<130 ->
  Z.testbit (Z.shiftl (Z.ones 130) (PtwMask.start t)) (i+PtwMask.start q) = (q =? t).
Proof.
  intros T Q I. unfold PtwMask.start. destruct (q =? t) eqn:B.
  - apply Z.eqb_eq in B. rewrite Z.shiftl_spec,Z.ones_spec_low by lia. reflexivity.
  - apply Z.eqb_neq in B. destruct (Z_lt_ge_dec q t).
    + rewrite Z.shiftl_spec,Z.ones_spec_high by lia. reflexivity.
    + rewrite Z.shiftl_spec_low by lia. reflexivity.
Qed.
Lemma slice d st q :
  observed d st -> 0<=PtwCache.idx q<64 ->
  cut (PtwArray.data st) (PtwLayout.offset q) 130 =
    if write st q then cut (ArbBus.val st fan) (PtwLayout.offset q) 130
    else cut (ArbBus.val st entries) (PtwLayout.offset q) 130.
Proof.
  intros H Q. destruct (PtwMask.shape _ _ H) as [T M].
  assert (W:0<=PtwLayout.offset q /\ PtwLayout.offset q+130<=8320)
    by (unfold PtwLayout.offset,PtwMask.start;lia).
  unfold PtwArray.data,write. destruct (PtwArray.enabled st);[|reflexivity].
  cbn [andb].
  destruct (PtwCache.idx q =? PtwMask.tail st) eqn:G;
    apply Z.bits_inj;intro i;unfold cut;rewrite !MatchDiagTrace.slice_bits by lia;
    destruct ((i <? 0) || (130 <=? i)) eqn:E;[reflexivity| |reflexivity|];
    rewrite orb_false_iff,Z.ltb_ge,Z.leb_gt in E;unfold updated;
    rewrite Z.lor_spec,!Z.land_spec,MatchFtqEdge.invert_bit by lia;
    unfold PtwLayout.offset;rewrite M,(mask_bit _ _ i T Q ltac:(lia)), G;cbn [andb orb negb];now rewrite ?orb_false_r.
Qed.
Lemma written d st q : observed d st -> layout q ->
  cut (PtwArray.data st) (PtwLayout.offset q) 130 =
    if write st q then PtwAligned.packet st true else read st q.
Proof.
  intros H (Q & A & B & _).
  assert (W:0<=PtwLayout.offset q /\ PtwLayout.offset q+130<=8320)
    by (unfold PtwLayout.offset,PtwMask.start;lia).
  rewrite (slice d st q H Q).
  rewrite (ArbBus.slice d st fan (PtwLayout.offset q) 130 _ H (proj1 PtwArray.source) ltac:(lia) ltac:(lia)
    ltac:(rewrite (proj2 PtwArray.source);lia) B).
  rewrite (ArbBus.slice d st entries (PtwLayout.offset q) 130 _ H (proj1 memory) ltac:(lia) ltac:(lia)
    ltac:(rewrite (proj2 memory);lia) A). reflexivity.
Qed.
Theorem step start env snaps j q :
  DutTrace.legal start env snaps (S j) -> In q ways ->
  let st:=fst (snaps j) in
  read (fst (snaps (S j))) q=if write st q then PtwAligned.packet st true else read st q.
Proof.
  intros L W st. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  pose proof (member _ W) as V. destruct V as (Q & A & B & C).
  pose proof (Capture.capture _ _ _ H U _ _ _ C) as K.
  change (read (fst (snaps (S j))) q=cut (word st 329514) (PtwLayout.offset q) 130) in K.
  rewrite (bus_value d st H) in K. exact (eq_trans K (written _ _ _ H (member _ W))).
Qed.
End PtwWrite.
