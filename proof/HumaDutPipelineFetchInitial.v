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
From Huma Require Import HumaDutWalkNextBareTrace HumaDutPtwNextLineWrite HumaDutPtwNextOneHot HumaDutPtwNextPayload
  HumaDutPtwNextCanonical HumaDutPtwNextIwalk HumaDutInput HumaDutRetire.
From Huma Require Import HumaDutPtwNextLineHistory HumaDutPipelineVpnLayout HumaDutPipelineVpnSource HumaDutPipelineVpnRefill.
From Huma Require Import HumaDutPtwNextTags.
From Huma Require Import HumaDutPipelineFetchVpnEdge HumaDutMatchExtract.
Module PipelineFetchInitial.
Import StqWrite ArbBus.
Definition saved:=Cat
 (Cat (Cat (Wire 1 (Tap 262126 1 None 867 316)) (Wire 1 (Tap 262129 1 None 867 319)))
      (Cat (Wire 20 (Tap 262132 20 None 867 322)) (Wire 2 (Tap 262125 2 None 867 315))))
 (Cat (Cat (Wire 32 (Tap 262130 32 None 867 320)) (Wire 2 (Tap 262127 2 None 867 317)))
      (Cat (Wire 1 (Tap 262128 1 None 867 318)) (Wire 1 (Tap 262131 1 None 867 321)))).
Definition lower:=Cat (Cat (Zero 2) (Wire 32 (Tap 235481 32 None 848 840)))
 (Cat (Wire 2 (Tap 235493 2 None 848 852)) (Wire 2 (Tap 235490 32 (Some 18) 848 849))).
Definition select59:=Tap 159371 60 (Some 59) 115 265.
Lemma pins:valid saved /\ valid lower /\ proper 1 select59.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Section Step.
Variables d st:State.
Hypothesis H:observed d st.
Lemma restored:flag st 160117=false ->
 cut (word st 159371) 59 1=word st 262126 /\
 cut (word st 159371) 58 1=word st 262129 /\
 cut (word st 159371) 38 20=word st 262132.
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
 pose proof (proj1 pins) as P.
 rewrite (PipelineFetchVpnEdge.value_mux _ _ 159371 60 115 265 159370 (RV.lit 60 0) (expr saved) _ 0 _ H
   ltac:(vm_compute;reflexivity) ltac:(lia) X ltac:(split;[lia|reflexivity]) (evaluate _ _ _ H P)).
 split;[|split].
 - exact (ArbBus.slice d st saved 59 1 (Some (Tap 262126 1 None 867 316)) H P ltac:(lia) ltac:(lia) ltac:(vm_compute;discriminate) eq_refl).
 - exact (ArbBus.slice d st saved 58 1 (Some (Tap 262129 1 None 867 319)) H P ltac:(lia) ltac:(lia) ltac:(vm_compute;discriminate) eq_refl).
 - exact (ArbBus.slice d st saved 38 20 (Some (Tap 262132 20 None 867 322)) H P ltac:(lia) ltac:(lia) ltac:(vm_compute;discriminate) eq_refl).
Qed.
Lemma current:flag st 160117=false ->
 cut (word st 330097) 59 1=1 /\
 cut (word st 330097) 58 1=(if flag st 262126 then word st 262129 else 0) /\
 cut (word st 330097) 38 20=(if flag st 262126 then word st 262132 else word st 158937).
Proof.
 intro F. destruct (restored F) as [A [B C]].
 pose proof (RobFlags.bit_at d st H select59 (proj2 (proj2 pins))) as U.
 change (ev d st (tap_expr 1 select59)=value 1 (Z.b2z (cut (word st 159371) 59 1=?1))) in U.
 rewrite A in U. fold (flag st 262126) in U.
 pose proof (PhysicalPc.get _ _ H 158937 20 110 171 ltac:(vm_compute;auto)) as [V W].
 pose proof (join_value d st 2 20 (RV.lit 2 2) (node 158937) 2 (word st 158937) ltac:(lia) ltac:(lia) eq_refl W) as Hi.
 pose proof (join_value d st 22 38 _ _ _ _ ltac:(lia) ltac:(lia) Hi (proj2 (evaluate _ _ _ H (proj1 (proj2 pins))))) as D.
 pose proof (PhysicalPc.get _ _ H 159371 60 115 265 ltac:(vm_compute;auto)) as [X Y].
 assert (Z0:word st 330097=if flag st 262126 then word st 159371 else parts (parts 2 (word st 158937) 2 20) (val st lower) 22 38).
 { apply (MatchFtqBus.same d st _ 60). split.
   - destruct (flag st 262126);[exact X|exact (ArbBus.range _ _ 22 38 ltac:(lia) ltac:(lia))].
   - apply (compute _ _ H 330097 60 119 290 (VExprCond (tap_expr 1 select59) (node 159371)
      (join 60 38 (join 22 20 (RV.lit 2 2) (node 158937)) (expr lower))) _ ltac:(vm_compute;reflexivity)).
     apply Pack.resize_same;[lia|destruct (flag st 262126);[exact X|exact (ArbBus.range _ _ 22 38 ltac:(lia) ltac:(lia))]|].
     unfold ev. cbn [evalExpr]. fold (ev d st). change (ev d st (node 159371)=value 60 (word st 159371)) in Y. replace (22+38) with 60 in D by reflexivity. replace (2+20) with 22 in D by reflexivity. rewrite U,Y,D. destruct (flag st 262126);reflexivity. }
 rewrite Z0. destruct (flag st 262126) eqn:G.
 - apply Z.eqb_eq in G. rewrite A,B,C,G. auto.
 - rewrite !StqWrite.cut_split by lia. cbn [Z.ltb].
   change (1=1 /\ 0=0 /\ cut (word st 158937) 0 20=word st 158937).
   rewrite cut_zero,Z.mod_small by lia. auto.
Qed.
End Step.
End PipelineFetchInitial.
