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
From Huma Require Import HumaDutPtwNextCanonical HumaDutPipelineFetchSlow HumaDutSelect.
Module PipelineFetchMiss.
Section Run.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Local Notation B:=(PhysicalGuard.read d st).
Lemma controls:flag st 177151=true -> flag st 160081=false /\ flag st 160082=false /\
 flag st 160114=true /\ flag st 160083=(flag st 160006 || flag st 159860).
Proof.
 intro P.
destruct (PtwDirect.hit _ _ H 177151 360 599 160114 177150 360 168 94 728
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
 rewrite (ReadRoute.bit_value _ _ _ _ G),(ReadRoute.bit_value _ _ _ _ R),A,B,(PtwCanonical.canonical _ _ H).
 repeat split.
Qed.
Lemma response: flag st 177151=true -> flag st 160120=true -> flag st 160083=false -> word st 330093<>0.
Proof.
 intros En Done Z0 Raw. destruct (controls En) as (X&Y&R&_).
 destruct PtwSelect.controls as [A [D C]].
  pose proof (tap_bit _ _ H _ _ _ A) as I.
  pose proof (tap_bit _ _ H _ _ _ D) as J.
  pose proof (tap_bit _ _ H _ _ _ C) as K.
  rewrite X in I. rewrite Y in J. rewrite Z0 in K.

 pose proof (tap_bit _ _ H 160114 360 168 ltac:(vm_compute;auto)) as Req. rewrite R in Req.
 pose proof (PhysicalPc.get _ _ H 330093 2 197 80 ltac:(vm_compute;auto)) as Code. rewrite Raw in Code.
 pose proof (LoadLogic.mux _ _ H 329715 361 0 2 160114 (node 330093) (RV.lit 2 0) true 0 0
   ltac:(vm_compute;reflexivity) ltac:(lia) Req Code ltac:(split;[lia|reflexivity])) as S0.
 pose proof (PtwAddress.inactive d st H U 329716 365 296 160083 381483 329715 887 2 0
   ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) K S0) as S1.
 pose proof (PtwAddress.inactive d st H U 329717 378 364 160082 381484 329716 888 2 0
   ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) J S1) as S2.
 pose proof (PtwAddress.inactive d st H U 329718 380 514 160081 381485 329717 889 2 0
   ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) I S2) as S3.
 pose proof (LoadLogic.mux d st H 329736 434 3 2 160083 (node 160084) (node 329718)
   false _ 0 ltac:(vm_compute;reflexivity) ltac:(lia) K
   (PhysicalPc.get _ _ H 160084 2 431 509 ltac:(vm_compute;auto)) S3) as P.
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
    value 1 (Z.b2z false)).
  { rewrite L. change (value 1 (Z.b2z (bitSlice (word st 329738) 0 1=?1))=value 1 (Z.b2z false)).
    rewrite M. reflexivity. }
  assert (L1:ev d st (tap_expr 1 (Tap 329738 2 (Some 1) 440 624)) =
    value 1 (Z.b2z false)).
  { rewrite W. change (value 1 (Z.b2z (bitSlice (word st 329738) 1 2=?1))=value 1 (Z.b2z false)).
    rewrite M. reflexivity. }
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
 assert (F160118:B 160118 false).
 { apply (compute _ _ H 160118 1 451 938 (VExprBinOp VBinEq (join 2 1 (node 329714) (node 329869)) (RV.lit 2 1)) _
      ltac:(vm_compute;reflexivity)).
   unfold PhysicalGuard.read in HX,LX. unfold ev,RV.resize,join,RV.cast,node. cbn [evalExpr]. rewrite HX,LX. reflexivity. }
 assert (F160121:B 160121 false).
 { apply (compute _ _ H 160121 1 451 939 (VExprBinOp VBinEq (join 2 1 (node 329714) (node 329869)) (RV.lit 2 2)) _
      ltac:(vm_compute;reflexivity)).
   unfold PhysicalGuard.read in HX,LX. unfold ev,RV.resize,join,RV.cast,node. cbn [evalExpr]. rewrite HX,LX. reflexivity. }
 pose proof (CsrIrq.lor _ _ H 160119 453 18 160118 160121 _ _ ltac:(vm_compute;reflexivity) F160118 F160121) as Fail.
 rewrite (ReadRoute.bit_value _ _ _ _ (CsrIrq.land _ _ H 160120 455 305 160114 160119 _ _ ltac:(vm_compute;reflexivity) Req Fail)) in Done. change (false=true) in Done. exact (Bool.diff_false_true Done).
Qed.
Lemma route:flag st 177151=true -> flag st 160120=true ->
 flag st 177152=true \/ flag st 159860=true.
Proof.
 intros P V. destruct (controls P) as (X&Y&R&Z).
 pose proof (tap_bit _ _ H 160114 360 168 ltac:(vm_compute;auto)) as Req. rewrite R in Req.
 pose proof (CsrIrq.lor _ _ H 177152 393 171 160006 329870 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 160006 156 334 ltac:(vm_compute;auto)) (tap_bit _ _ H 329870 391 749 ltac:(vm_compute;auto))) as Or.
 rewrite (ReadRoute.bit_value _ _ _ _ Or).
 destruct (flag st 159860);[now right|]. left. destruct (flag st 160006);[reflexivity|]. cbn in Z |- *.
 pose proof (response P V Z) as Code.
 assert (A:flag st 330094=true).
 { destruct (flag st 330094) eqn:N;[reflexivity|]. contradiction (MatchFtqBus.same _ _ _ _ _ (PipelineFetchSlow.raw _ _ H U N)). }
 destruct PtwSelect.controls as [Ca [Cb Cc]].
 pose proof (tap_bit _ _ H _ _ _ Ca) as I. rewrite X in I.
 pose proof (tap_bit _ _ H _ _ _ Cb) as J. rewrite Y in J.
 pose proof (tap_bit _ _ H _ _ _ Cc) as K. rewrite Z in K.
 assert (Zero:good d st 1 (RV.lit 1 0) (Z.b2z false)) by (split;[cbn;lia|reflexivity]).
 pose proof (ReadTree.select_bit _ _ H 329719 361 1 160114 (node 330094) (RV.lit 1 0)
    true _ false ltac:(vm_compute;reflexivity) Req
    (ReadTree.good_bit _ _ _ _ (tap_bit _ _ H 330094 156 333 ltac:(vm_compute;auto))) Zero) as S0. rewrite A in S0.
 pose proof (PtwNext.pass _ _ H U 329720 365 297 160083 381486 329719 8 890 true ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) K S0) as S1.
 pose proof (PtwNext.pass _ _ H U 329721 378 365 160082 381487 329720 8 891 true ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) J S1) as S2.
 pose proof (PtwNext.pass _ _ H U 329722 380 515 160081 381488 329721 8 892 true ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) I S2) as S3.
 pose proof (ReadTree.select_bit _ _ H 329840 381 662 160083 (RV.lit 1 0) (node 329722) false false true ltac:(vm_compute;reflexivity) K Zero (ReadTree.good_bit _ _ _ _ S3)) as S4.
 pose proof (PtwNext.pass _ _ H U 329841 383 840 160082 381568 329840 8 972 true ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) J S4) as S5.
 pose proof (PtwNext.pass _ _ H U 329842 385 2 160081 381569 329841 8 973 true ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) I S5) as S6.
 pose proof (ReadTree.select_bit _ _ H 329859 387 269 160082 (RV.lit 1 0) (node 329842) false false true ltac:(vm_compute;reflexivity) J Zero (ReadTree.good_bit _ _ _ _ S6)) as S7.
 pose proof (PtwNext.pass _ _ H U 329860 389 153 160081 381579 329859 8 983 true ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) I S7) as S8.
 pose proof (ReadTree.select_bit _ _ H 329870 391 749 160081 (RV.lit 1 0) (node 329860) false false true ltac:(vm_compute;reflexivity) I Zero (ReadTree.good_bit _ _ _ _ S8)) as S9.
 exact (ReadRoute.bit_value _ _ _ _ S9).
Qed.
End Run.
End PipelineFetchMiss.
