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
From Huma Require Import HumaDutPtwNextThreshold HumaDutPtwNextAddress HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextSelect.
From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutPtwNextPacked HumaDutPtwNextSelectCheck
  HumaDutWalkNextBarePhase HumaDutWalkNextBareIdle HumaDutPtwNextLookupRecords.
From Huma Require Import HumaDutPtwNextPpn HumaDutPtwNextResult HumaDutPtwNextPayload
  HumaDutPtwNextAligned HumaDutPtwNextObserved HumaDutPtwNextKeep HumaDutPtwNextValid
  HumaDutPtwNextPage HumaDutPtwNextDirect.
From Huma Require HumaWalkChecker.
From Huma Require Import HumaDutCsrIrq HumaDutPtwNextTranslated.
Module PtwCanonical.
Import ArbBus.
Definition bit19:=Tap 158937 20 (Some 19) 110 171.
Fixpoint repeat_sign n:=match n with O=>Wire 1 bit19|S i=>Cat (repeat_sign i) (repeat_sign i) end.
Fixpoint rep n x:=match n with O=>x|S i=>parts (rep i x) (rep i x) (width (repeat_sign i)) (width (repeat_sign i)) end.
Lemma shape st n : val st (repeat_sign n)=rep n (pick st 1 bit19).
Proof. induction n;[reflexivity|]. cbn [repeat_sign val rep]. rewrite IHn. reflexivity. Qed.
Definition extension:=repeat_sign 5.
Lemma valid_twice x : valid x -> 0<width x<2^32 -> valid (Cat x x).
Proof. intros V W. exact (conj V (conj V (conj (proj1 W) W))). Qed.
Lemma valid_ext : valid extension.
Proof.
  unfold extension. cbn [repeat_sign].
  do 5 (apply valid_twice;[|vm_compute;repeat split;discriminate]).
  vm_compute;repeat constructor;discriminate.
Qed.
Lemma cert :
  row_at cells 115 397=Some (assignment 159996 1 (VExprUniOp VUniNot (expr extension))) /\
  row_at cells 115 398=Some (assignment 159997 1 (VExprBinOp VBinEq (expr extension) (RV.lit 32 (2^32-1)))).
Proof. vm_compute;split;reflexivity. Qed.
Section Local.
Variables d st:State.
Hypothesis H:observed d st.
Lemma canonical : flag st 160082=false.
Proof.
  pose proof (proj2 (evaluate d st extension H valid_ext)) as G.
  unfold extension in G. rewrite shape in G.
  pose proof (proj1 (good_tap d st H 1 bit19 ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate))) as W.
  assert (Q:pick st 1 bit19=0 \/ pick st 1 bit19=1) by lia.
  assert (E: PhysicalGuard.read d st 159996 (pick st 1 bit19=?0)).
  { apply (compute _ _ H _ _ _ _ _ _ (proj1 cert)).
    unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in G. unfold extension. rewrite G.
    destruct Q as [X|X];rewrite X;reflexivity. }
  assert (F: PhysicalGuard.read d st 159997 (pick st 1 bit19=?1)).
  { apply (compute _ _ H _ _ _ _ _ _ (proj2 cert)).
    unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in G. unfold extension. rewrite G.
    destruct Q as [X|X];rewrite X;reflexivity. }
  pose proof (CsrIrq.lor _ _ H 159998 119 358 159996 159997 _ _ ltac:(vm_compute;reflexivity) E F) as A.
  pose proof (WalkIdle.inv _ _ H 159999 122 347 159998 _ ltac:(vm_compute;reflexivity) A) as B.
  pose proof (CsrIrq.land _ _ H 160082 360 597 160114 159999 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 160114 360 168 ltac:(vm_compute;auto)) B) as C.
  rewrite (ReadRoute.bit_value _ _ _ _ C). destruct Q as [X|X];rewrite X;apply andb_false_r.
Qed.
Lemma selected : flag st 177151=true ->
  flag st 160006=true \/ flag st 159860=true -> PtwSelect.valid st.
Proof.
  intros P M. destruct (PtwDirect.hit _ _ H 177151 360 599 160114 177150 360 168 94 728
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) P) as [A B].
  pose proof (tap_bit _ _ H 159995 32 444 ltac:(vm_compute;auto)) as X.
  pose proof (WalkIdle.inv _ _ H 177150 94 728 159995 _ ltac:(vm_compute;reflexivity) X) as N.
  rewrite (ReadRoute.bit_value _ _ _ _ N) in B. apply negb_true_iff in B.
  pose proof (tap_bit _ _ H 160114 360 168 ltac:(vm_compute;auto)) as Y.
  pose proof (CsrIrq.land _ _ H 160081 360 596 160114 159995 _ _ ltac:(vm_compute;reflexivity) Y X) as G.
  pose proof (CsrIrq.lor _ _ H 160007 157 324 160006 159860 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 160006 156 334 ltac:(vm_compute;auto))
    (tap_bit _ _ H 159860 132 0 ltac:(vm_compute;auto))) as F.
  pose proof (CsrIrq.land _ _ H 160083 360 598 160114 160007 _ _ ltac:(vm_compute;reflexivity) Y F) as R.
  unfold PtwSelect.valid. rewrite (ReadRoute.bit_value _ _ _ _ G),(ReadRoute.bit_value _ _ _ _ R),A,B,canonical.
  apply orb_true_iff in M. rewrite M. repeat split.
Qed.
End Local.
End PtwCanonical.
