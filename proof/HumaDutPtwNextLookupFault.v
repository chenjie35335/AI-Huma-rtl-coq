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
Module PtwLookupFault.
Section Run.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st) (V:PtwSelect.valid st) (R:flag st 160114=true).
Local Notation B:=(PhysicalGuard.read d st).
Lemma decision : flag st 160122=flag st 160018.
Proof.
  destruct V as (X & Y & Z0). destruct PtwSelect.controls as [A [D C]].
  pose proof (tap_bit _ _ H _ _ _ A) as I.
  pose proof (tap_bit _ _ H _ _ _ D) as J.
  pose proof (tap_bit _ _ H _ _ _ C) as K.
  rewrite X in I. rewrite Y in J. rewrite Z0 in K.
  pose proof (WalkIdle.inv _ _ H 160019 427 728 160018 _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 160018 424 28 ltac:(vm_compute;auto))) as E.
  pose proof (LoadLogic.mux d st H 160084 431 509 2 160019 (RV.lit 2 1) (RV.lit 2 2) _ 1 2
    ltac:(vm_compute;reflexivity) ltac:(lia) E ltac:(split;[lia|reflexivity]) ltac:(split;[lia|reflexivity])) as G.
  pose proof (LoadLogic.mux d st H 329736 434 3 2 160083 (node 160084) (node 329718)
    true _ (word st 329718) ltac:(vm_compute;reflexivity) ltac:(lia) K G
    (PhysicalPc.get _ _ H 329718 2 380 514 ltac:(vm_compute;auto))) as P.
  pose proof (PtwAddress.inactive d st H U 329737 436 960 160082 381497 329736 901 2 _
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) J P) as Q.
  pose proof (PtwAddress.inactive d st H U 329738 440 624 160081 381498 329737 902 2 _
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) I Q) as T.
  pose proof (MatchFtqBus.same _ _ _ _ _ T) as M.
  pose proof (RobFlags.bit_at d st H (Tap 329738 2 (Some 0) 440 624)
    ltac:(vm_compute;repeat constructor;discriminate)) as L.
  pose proof (RobFlags.bit_at d st H (Tap 329738 2 (Some 1) 440 624)
    ltac:(vm_compute;repeat constructor;discriminate)) as W.
  assert (L0:ev d st (tap_expr 1 (Tap 329738 2 (Some 0) 440 624)) =
    value 1 (Z.b2z (negb (flag st 160018)))).
  { rewrite L. change (value 1 (Z.b2z (bitSlice (word st 329738) 0 1=?1))=value 1 (Z.b2z (negb (flag st 160018)))).
    rewrite M. destruct (flag st 160018);reflexivity. }
  assert (L1:ev d st (tap_expr 1 (Tap 329738 2 (Some 1) 440 624)) =
    value 1 (Z.b2z (flag st 160018))).
  { rewrite W. change (value 1 (Z.b2z (bitSlice (word st 329738) 1 2=?1))=value 1 (Z.b2z (flag st 160018))).
    rewrite M. destruct (flag st 160018);reflexivity. }
  assert (Zero:good d st 1 (RV.lit 1 0) (Z.b2z false)) by (split;[cbn;lia|reflexivity]).
  assert (One:good d st 1 (RV.lit 1 1) (Z.b2z true)) by (split;[cbn;lia|reflexivity]).
  assert (Bound:forall b,0<=Z.b2z b<2^1) by (intros [];cbn;lia).
  pose proof (ReadTree.select_bit _ _ H 329850 444 86 160082 (RV.lit 1 0)
    (tap_expr 1 (Tap 329738 2 (Some 0) 440 624)) false false _ ltac:(vm_compute;reflexivity)
    J Zero (conj (Bound _) L0)) as Lo.
  pose proof (ReadTree.select_bit _ _ H 329867 444 87 160082 (RV.lit 1 1)
    (tap_expr 1 (Tap 329738 2 (Some 1) 440 624)) false true _ ltac:(vm_compute;reflexivity)
    J One (conj (Bound _) L1)) as Hi.
  pose proof (PtwNext.pass _ _ H U 329851 447 575 160081 381574 329850 8 978 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) I Lo) as LS.
  pose proof (PtwNext.pass _ _ H U 329868 447 576 160081 381582 329867 8 986 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) I Hi) as HS.
  pose proof (ReadTree.select_bit _ _ H 329714 451 214 160081 (RV.lit 1 0) (node 329868)
    false false _ ltac:(vm_compute;reflexivity) I Zero (ReadTree.good_bit _ _ _ _ HS)) as HX.
  pose proof (ReadTree.select_bit _ _ H 329869 451 213 160081 (RV.lit 1 1) (node 329851)
    false true _ ltac:(vm_compute;reflexivity) I One (ReadTree.good_bit _ _ _ _ LS)) as LX.
  assert (F : B 160121 (flag st 160018)).
  { apply (compute _ _ H 160121 1 451 939 (VExprBinOp VBinEq (join 2 1 (node 329714) (node 329869)) (RV.lit 2 2)) _
      ltac:(vm_compute;reflexivity)).
    unfold PhysicalGuard.read in HX,LX.
    unfold ev,RV.resize,join,RV.cast,node. cbn [evalExpr]. rewrite HX,LX. destruct (flag st 160018);reflexivity. }
  pose proof (tap_bit _ _ H 160114 360 168 ltac:(vm_compute;auto)) as G0. rewrite R in G0.
  exact (ReadRoute.bit_value _ _ _ _ (CsrIrq.land _ _ H 160122 453 19 160114 160121 _ _
    ltac:(vm_compute;reflexivity) G0 F)).
Qed.
End Run.
End PtwLookupFault.
