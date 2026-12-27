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
Module PipelineVpnLevelLayout.
Import ArbBus PtwLine PtwLineArray StqWrite.
Definition fresh:=Tap 329872 122 (Some 1) 391 751.
Definition lvl n:=port (ReadZero.id (lev (row n))-2) 1.
Definition layout n:=
  ArbBus.field fan (PtwLine.pos n) 60=Some (Some fresh) /\
  ArbBus.field entries (PtwLine.pos n+49) 1=Some (Some (lvl n)) /\
  Capture.ff 1 (lvl n) (din n 49).
Lemma checked n:(n<64)%nat -> layout n.
Proof. do 64 (destruct n;[intro;vm_compute;repeat constructor;discriminate|]);lia. Qed.
Lemma forward d st n i : observed d st -> (n<64)%nat -> 0<=i<60 ->
  cut (val st fan) (PtwLine.pos n+i) 1=cut (word st 329872) (1+i) 1.
Proof.
  intros H N I. assert (J:0<=PtwLine.pos n /\ PtwLine.pos n+60<=3840) by (unfold PtwLine.pos;lia).
  rewrite <- (WalkPhase.nested (val st fan) (PtwLine.pos n) 60 i 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  rewrite (ArbBus.slice d st fan (PtwLine.pos n) 60 (Some fresh) H (proj1 source) ltac:(lia) ltac:(lia)
    ltac:(rewrite (proj2 source);lia) (proj1 (checked n N))).
  exact (WalkPhase.nested (word st 329872) 1 60 i 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.
Definition content st n:=pick st 1 (lvl n).
Lemma held d st n:observed d st -> (n<64)%nat ->
 cut (val st entries) (PtwLine.pos n+49) 1=content st n.
Proof.
 intros H N. unfold content.
 exact (ArbBus.slice d st entries (PtwLine.pos n+49) 1 _ H (proj1 memory)
      ltac:(unfold PtwLine.pos;lia) ltac:(lia) ltac:(rewrite (proj2 memory);unfold PtwLine.pos;lia) (proj1 (proj2 (checked n N)))).
Qed.
Lemma edge start env snaps t n : DutTrace.legal start env snaps (S t) -> (n<64)%nat ->
  content (fst (snaps (S t))) n =
  cut (word (fst (snaps t)) 330363) (PtwLine.pos n+49) 1.
Proof.
  intros L N. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  exact (Capture.capture _ _ _ H U _ _ _ (proj2 (proj2 (checked n N)))).
Qed.
End PipelineVpnLevelLayout.

