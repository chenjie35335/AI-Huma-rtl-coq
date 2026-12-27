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
From Huma Require Import HumaDutPipelineFetchSlowPath.
Module PipelineFetchConsume.
Section Local.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Local Notation B:=(PhysicalGuard.read d st).
Local Notation F:=(flag st).
Lemma release: F 160117=false -> F 160116=F 329870.
Proof.
 pose proof (tap_bit _ _ H 260321 865 1262 ltac:(vm_compute;auto)) as A.
 pose proof (tap_bit _ _ H 158743 14 108 ltac:(vm_compute;auto)) as B.
 pose proof (lor _ _ H 160117 57 320 (node 260321) (node 158743) _ _ ltac:(vm_compute;reflexivity) A B) as C.
 rewrite (ReadRoute.bit_value _ _ _ _ C),orb_false_iff. intros [R S0]. rewrite R in A. rewrite S0 in B.
 pose proof (ReadTree.select_bit _ _ H 159369 105 671 158743 (node 159339) (RV.lit 1 0)
  _ _ false ltac:(vm_compute;reflexivity) B (ReadTree.good_bit _ _ _ _ (tap_bit _ _ H 159339 96 185 ltac:(vm_compute;auto)))
  ltac:(split;[cbn;lia|reflexivity])) as Y.
 pose proof (ReadTree.select_bit _ _ H 159370 110 168 260321 (RV.lit 1 0) (node 159369)
  _ false false ltac:(vm_compute;reflexivity) A ltac:(split;[cbn;lia|reflexivity]) (ReadTree.good_bit _ _ _ _ Y)) as X.
 exact (ReadRoute.bit_value _ _ _ _ (PtwNext.lor _ _ H 160116 393 170 (node 159370) (node 329870) _ _ ltac:(vm_compute;reflexivity) X (tap_bit _ _ H 329870 391 749 ltac:(vm_compute;auto)))).
Qed.
Lemma consume: F 160117=false -> F 160116=true -> F 271565=true.
Proof.
 intros C V. rewrite (release C) in V.
 destruct (PipelineFetchSlowPath.conditions _ _ H U V) as (_&_&_&_&_&_&R).
 pose proof (PtwNext.land _ _ H 159374 119 291 (node 271565) (node 159373) _ _ ltac:(vm_compute;reflexivity)
  (tap_bit _ _ H 271565 874 313 ltac:(vm_compute;auto)) (tap_bit _ _ H 159373 115 266 ltac:(vm_compute;auto))) as A.
 rewrite (ReadRoute.bit_value _ _ _ _ A),andb_true_iff in R. exact (proj1 R).
Qed.
Lemma forward: F 160081=false -> F 160082=false -> F 160083=false -> F 160114=true -> F 330094=true -> F 329870=true.
Proof.
 intros X Y Z R A.
 pose proof (tap_bit _ _ H 160114 360 168 ltac:(vm_compute;auto)) as Req. rewrite R in Req.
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
Lemma silent:F 329870=false -> F 160081=false -> F 160082=false -> F 160083=false -> F 160114=true ->
 F 160023=false -> (pick st 1 PipelineFetchSlowPath.request=?1)=true -> F 159374=false.
Proof.
 intros N0 X0 Y0 Z1 R0. assert (N:F 330094=false).
 { destruct (F 330094) eqn:K;[rewrite (forward X0 Y0 Z1 R0 K) in N0;discriminate|reflexivity]. }
 set (t:=Tap 330097 60 (Some 58) 119 290).
 pose proof (RobFlags.bit_at _ _ H t ltac:(unfold t;vm_compute;repeat constructor;discriminate)) as A.
 pose proof (tap_bit _ _ H 160023 124 355 ltac:(vm_compute;auto)) as X.
 pose proof (tap_bit _ _ H 159374 119 291 ltac:(vm_compute;auto)) as Y.
 assert (Z0:good d st 2 (RV.lit 2 0) 0) by (split;[cbn;lia|reflexivity]).
 assert (Gate: F 160023=false -> (pick st 1 t=?1)=true -> F 159374=false).
 { intros G T. rewrite G in X. rewrite T in A.
  pose proof (ReadTree.select_bit _ _ H 330056 122 279 159374 (RV.lit 1 1) (RV.lit 1 0)
    _ true false ltac:(vm_compute;reflexivity) (tap_bit _ _ H 159374 119 291 ltac:(vm_compute;auto))
    ltac:(split;[cbn;lia|reflexivity]) ltac:(split;[cbn;lia|reflexivity])) as M.

   pose proof (mux_value _ _ H 330057 1 124 357 (tap_expr 1 t) 330056 381719
     (Z.b2z (if F 159374 then true else false)) ltac:(unfold t;vm_compute;reflexivity)
     ltac:(lia) ltac:(destruct (F 159374);cbn;lia) A M (U 381719 8%nat 1123%nat ltac:(vm_compute;reflexivity))) as J.
   pose proof (PtwNext.pass _ _ H U 330058 129 885 160023 381720 330057 8 1124 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) X J) as K.
   assert (V:B 330085 (if F 159374 then true else false)).
   { apply (compute _ _ H 330085 1 131 190 (VExprCond (tap_expr 1 t) (node 330058) (RV.lit 1 0)) _ ltac:(unfold t;vm_compute;reflexivity)).
     unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in A. unfold PhysicalGuard.read in K.
     rewrite A,K. destruct (F 159374);reflexivity. }
   pose proof (PtwNext.pass _ _ H U 330086 133 603 160023 381737 330085 8 1141 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) X V) as Q.
   pose proof (ReadTree.select_bit _ _ H 330094 156 333 160023 (RV.lit 1 0) (node 330086)
     false false _ ltac:(vm_compute;reflexivity) X ltac:(split;[cbn;lia|reflexivity]) (ReadTree.good_bit _ _ _ _ Q)) as D.
   rewrite (ReadRoute.bit_value _ _ _ _ D) in N. destruct (F 159374);[discriminate|reflexivity]. }
 exact Gate.
Qed.
End Local.
End PipelineFetchConsume.
