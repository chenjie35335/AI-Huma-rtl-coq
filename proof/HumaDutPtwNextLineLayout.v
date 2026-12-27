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
Module PtwLineLayout.
Import ArbBus PtwLine PtwLineArray StqWrite.
Definition fresh:=Tap 329872 122 (Some 1) 391 751.
Definition layout n :=
  ArbBus.field fan (PtwLine.pos n) 60=Some (Some fresh) /\
  ArbBus.field entries (PtwLine.pos n+28) 1=Some (Some (payload n 1 0)) /\
  ArbBus.field entries (PtwLine.pos n+8) 20=Some (Some (payload n 20 2)) /\
  ArbBus.field entries (PtwLine.pos n+0) 8=Some (Some (payload n 8 1)).
Lemma checked n : (n<64)%nat -> layout n.
Proof. do 64 (destruct n;[intro;vm_compute;repeat split|]);lia. Qed.
Lemma slots n : (n<64)%nat -> flops n.
Proof. intro N. exact (proj2 (PtwLineCheck.ports n N (PtwLineHit.check n N))). Qed.
Definition stream st n i :=
  if i<?8 then cut (pick st 8 (payload n 8 1)) i 1
  else if i<?28 then cut (pick st 20 (payload n 20 2)) (i-8) 1
       else cut (pick st 1 (payload n 1 0)) (i-28) 1.
Lemma data_bit st n i : 0<=i<29 ->
  cut (PtwLineRead.content st n) i 1 = stream st n i.
Proof.
  intro I. unfold PtwLineRead.content,stream. cbn [fields val width].
  rewrite cut_split by lia. destruct (Z.ltb_spec i 8);destruct (Z.ltb_spec i 28);try lia;
    destruct (Z.ltb_spec i (20+8));try lia;try reflexivity;
    rewrite cut_split by lia;destruct (Z.ltb_spec i 8);try lia;reflexivity.
Qed.
Lemma forward d st n i : observed d st -> (n<64)%nat -> 0<=i<29 ->
  cut (val st fan) (PtwLine.pos n+i) 1=cut (word st 329872) (1+i) 1.
Proof.
  intros H N I. assert (J:0<=PtwLine.pos n /\ PtwLine.pos n+60<=3840) by (unfold PtwLine.pos;lia).
  rewrite <- (WalkPhase.nested (val st fan) (PtwLine.pos n) 60 i 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  rewrite (ArbBus.slice d st fan (PtwLine.pos n) 60 (Some fresh) H (proj1 source) ltac:(lia) ltac:(lia)
    ltac:(rewrite (proj2 source);lia) (proj1 (checked n N))).
  exact (WalkPhase.nested (word st 329872) 1 60 i 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.
Lemma read_bits st n i z : 0<=PtwLine.pos n -> 0<=i<29 ->
  cut z (PtwLine.pos n+28) 1=pick st 1 (payload n 1 0) ->
  cut z (PtwLine.pos n+8) 20=pick st 20 (payload n 20 2) ->
  cut z (PtwLine.pos n+0) 8=pick st 8 (payload n 8 1) ->
  stream st n i=cut z (PtwLine.pos n+i) 1.
Proof.
  intros J I A B C. unfold stream. rewrite <- A,<- B,<- C.
  destruct (Z.ltb_spec i 8);[|destruct (Z.ltb_spec i 28)];
    rewrite WalkPhase.nested by lia;f_equal;lia.
Qed.
Lemma held d st n i : observed d st -> (n<64)%nat -> 0<=i<29 ->
  cut (val st entries) (PtwLine.pos n+i) 1=cut (PtwLineRead.content st n) i 1.
Proof.
  intros H N I. destruct (checked n N) as (_ & A & B & C).
  assert (J:0<=PtwLine.pos n /\ PtwLine.pos n+60<=3840) by (unfold PtwLine.pos;lia).
  rewrite data_bit by lia. symmetry. apply read_bits;try lia.
  - exact (ArbBus.slice d st entries (PtwLine.pos n+28) 1 _ H (proj1 memory)
      ltac:(lia) ltac:(lia) ltac:(rewrite (proj2 memory);lia) A).
  - exact (ArbBus.slice d st entries (PtwLine.pos n+8) 20 _ H (proj1 memory)
      ltac:(lia) ltac:(lia) ltac:(rewrite (proj2 memory);lia) B).
  - exact (ArbBus.slice d st entries (PtwLine.pos n+0) 8 _ H (proj1 memory)
      ltac:(lia) ltac:(lia) ltac:(rewrite (proj2 memory);lia) C).
Qed.
Lemma edge start env snaps t n i : DutTrace.legal start env snaps (S t) -> (n<64)%nat -> 0<=i<29 ->
  cut (PtwLineRead.content (fst (snaps (S t))) n) i 1 =
  cut (word (fst (snaps t)) 330363) (PtwLine.pos n+i) 1.
Proof.
  intros L N I. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  destruct (slots n N) as [A [B C]]. rewrite data_bit by lia. apply read_bits;try (unfold PtwLine.pos;lia).
  - symmetry. exact (Capture.capture _ _ _ H U _ _ _ A).
  - symmetry. exact (Capture.capture _ _ _ H U _ _ _ B).
  - symmetry. exact (Capture.capture _ _ _ H U _ _ _ C).
Qed.
End PtwLineLayout.
