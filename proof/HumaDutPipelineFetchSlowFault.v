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
From Huma Require Import HumaDutPtwNextCanonical HumaDutSelect HumaDutPtwNextReady.
From Huma Require Import HumaDutPtwNextBypass.
From Huma Require Import HumaDutPipelineFetchSlowPath.
Import PipelineFetchSlowPath.
From Huma Require Import HumaDutPipelineFetchSlowCode HumaDutPipelineFetchMiss.
Module PipelineFetchSlowFault.
Section Run.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Local Notation B:=(PhysicalGuard.read d st).
Lemma status:flag st 177151=true -> flag st 160120=true -> flag st 329870=true ->
 flag st 160024=true /\ flag st 160122=flag st 160041.
Proof.
 intros En Done Slow. pose proof (conditions _ _ H U Slow) as Ctrl.
 pose proof (PipelineFetchSlowCode.code _ _ H U Ctrl) as Raw.
 destruct Ctrl as (X&Y&Z0&R&_).
 pose proof (PipelineFetchMiss.response _ _ H U En Done Z0) as NZ.
 destruct (flag st 160024);[split;[reflexivity|]|contradiction]. 
 destruct PtwSelect.controls as [A [D C]].
  pose proof (tap_bit _ _ H _ _ _ A) as I.
  pose proof (tap_bit _ _ H _ _ _ D) as J.
  pose proof (tap_bit _ _ H _ _ _ C) as K.
  rewrite X in I. rewrite Y in J. rewrite Z0 in K.

 pose proof (tap_bit _ _ H 160114 360 168 ltac:(vm_compute;auto)) as Req. rewrite R in Req.
 pose proof (PhysicalPc.get _ _ H 330093 2 197 80 ltac:(vm_compute;auto)) as Code. rewrite Raw in Code.
 pose proof (LoadLogic.mux _ _ H 329715 361 0 2 160114 (node 330093) (RV.lit 2 0) true (if flag st 160041 then 2 else 1) 0
   ltac:(vm_compute;reflexivity) ltac:(lia) Req Code ltac:(split;[lia|reflexivity])) as S0.
 pose proof (PtwAddress.inactive d st H U 329716 365 296 160083 381483 329715 887 2 (if flag st 160041 then 2 else 1)
   ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) K S0) as S1.
 pose proof (PtwAddress.inactive d st H U 329717 378 364 160082 381484 329716 888 2 (if flag st 160041 then 2 else 1)
   ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) J S1) as S2.
 pose proof (PtwAddress.inactive d st H U 329718 380 514 160081 381485 329717 889 2 (if flag st 160041 then 2 else 1)
   ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) I S2) as S3.
 pose proof (LoadLogic.mux d st H 329736 434 3 2 160083 (node 160084) (node 329718)
   false _ (if flag st 160041 then 2 else 1) ltac:(vm_compute;reflexivity) ltac:(lia) K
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
    value 1 (Z.b2z (negb (flag st 160041)))).
  { rewrite L. change (value 1 (Z.b2z (bitSlice (word st 329738) 0 1=?1))=value 1 (Z.b2z (negb (flag st 160041)))).
    rewrite M. destruct (flag st 160041);reflexivity. }
  assert (L1:ev d st (tap_expr 1 (Tap 329738 2 (Some 1) 440 624)) =
    value 1 (Z.b2z (flag st 160041))).
  { rewrite W. change (value 1 (Z.b2z (bitSlice (word st 329738) 1 2=?1))=value 1 (Z.b2z (flag st 160041))).
    rewrite M. destruct (flag st 160041);reflexivity. }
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
  assert (F : B 160121 (flag st 160041)).
  { apply (compute _ _ H 160121 1 451 939 (VExprBinOp VBinEq (join 2 1 (node 329714) (node 329869)) (RV.lit 2 2)) _
      ltac:(vm_compute;reflexivity)).
    unfold PhysicalGuard.read in HX,LX.
    unfold ev,RV.resize,join,RV.cast,node. cbn [evalExpr]. rewrite HX,LX. destruct (flag st 160041);reflexivity. }
  pose proof (tap_bit _ _ H 160114 360 168 ltac:(vm_compute;auto)) as G0. rewrite R in G0.
  exact (ReadRoute.bit_value _ _ _ _ (CsrIrq.land _ _ H 160122 453 19 160114 160121 _ _
    ltac:(vm_compute;reflexivity) G0 F)).
Qed.

End Run.
End PipelineFetchSlowFault.
