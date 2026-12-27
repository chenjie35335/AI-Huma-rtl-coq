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
From Huma Require Import HumaDutPipelineFetchInitial HumaDutPtwNextDirect.
Module PipelineFetchIssue.
Import StqWrite ArbBus PtwRefill.
Section Step.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Local Notation F:=(flag st).
Lemma through_input k p n c e a i b:
 row_at cells p n=Some (assignment k 1 (VExprCond c (node e) (node a))) ->
 input_at e 8 i -> ev d st c=value 1 0 ->
 PhysicalGuard.read d st a b -> PhysicalGuard.read d st k b.
Proof.
 intros T I Q A. destruct (U _ _ _ I) as [v V].
 apply (compute _ _ H _ _ _ _ _ _ T).
 unfold ev,RV.resize,RV.cast,node. cbn [evalExpr].
 unfold rd in V. unfold ev in Q. unfold PhysicalGuard.read in A. rewrite Q,V,A. destruct b;reflexivity.
Qed.
Lemma sent_path:F 329871=true ->
 F 160081=false /\ F 160082=false /\ F 160083=false /\ F 160114=true /\ F 160023=false /\
 cut (word st 330097) 58 1<>1 /\ F 177449=true.
Proof.
 intro Y.
 destruct (PtwDirect.miss _ _ H 329871 391 750 160081 329862 360 596 389 154
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) Y) as [C160081 Y329862].
 pose proof (PtwDirect.skip _ _ H U 329862 389 154 160081 381580 329861 984 360 596 387 270
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) C160081 Y329862) as Y329861.
 destruct (PtwDirect.miss _ _ H 329861 387 270 160082 329846 360 597 385 3
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) Y329861) as [C160082 Y329846].
 pose proof (PtwDirect.skip _ _ H U 329846 385 3 160081 381571 329844 975 360 596 383 841
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) C160081 Y329846) as Y329844.
 pose proof (PtwDirect.skip _ _ H U 329844 383 841 160082 381570 329843 974 360 597 381 663
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) C160082 Y329844) as Y329843.
 destruct (PtwDirect.miss _ _ H 329843 381 663 160083 329727 360 598 380 516
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) Y329843) as [C160083 Y329727].
 pose proof (PtwDirect.skip _ _ H U 329727 380 516 160081 381491 329726 895 360 596 378 366
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) C160081 Y329727) as Y329726.
 pose proof (PtwDirect.skip _ _ H U 329726 378 366 160082 381490 329724 894 360 597 365 298
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) C160082 Y329726) as Y329724.
 pose proof (PtwDirect.skip _ _ H U 329724 365 298 160083 381489 329723 893 360 598 361 2
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) C160083 Y329724) as Y329723.

 pose proof (ReadTree.select_bit _ _ H 329723 361 2 160114 (node 330095) (RV.lit 1 0)
    _ _ false ltac:(vm_compute;reflexivity) (tap_bit _ _ H 160114 360 168 ltac:(vm_compute;auto))
    (ReadTree.good_bit _ _ _ _ (tap_bit _ _ H 330095 156 332 ltac:(vm_compute;auto)))
    ltac:(split;[cbn;lia|reflexivity])) as V.
 rewrite (ReadRoute.bit_value _ _ _ _ V) in Y329723.
 destruct (F 160114) eqn:D;[rename Y329723 into Y330095|discriminate].
 destruct (PtwDirect.miss _ _ H 330095 156 332 160023 330089 124 355 133 602
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) Y330095) as [C160023 Y330089].
 pose proof (PtwDirect.skip _ _ H U 330089 133 602 160023 381738 330087 1142 124 355 131 189
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) C160023 Y330089) as Y330087.

 pose proof (RobFlags.bit_at _ _ H pending (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 ports))))))) as A.
 pose proof (tap_bit _ _ H 330073 129 883 ltac:(vm_compute;auto)) as R.
 assert (T:PhysicalGuard.read d st 330087 (if pick st 1 pending=?1 then false else F 330073)).
 { apply (compute _ _ H 330087 1 131 189 (VExprCond (tap_expr 1 pending) (RV.lit 1 0) (node 330073))
    _ ltac:(vm_compute;reflexivity)).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in A. unfold PhysicalGuard.read in R.
   rewrite A,R. destruct (pick st 1 pending=?1),(F 330073);reflexivity. }
 rewrite (ReadRoute.bit_value _ _ _ _ T) in Y330087.
 destruct (pick st 1 pending=?1) eqn:W;[discriminate|].
 apply Z.eqb_neq in W.
 pose proof (PtwDirect.skip _ _ H U 330073 129 883 160023 381730 330072 1134 124 355 122 277
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) C160023 Y330087) as Y330072.
 pose proof (through_input 330072 122 277 (tap_expr 1 pending) 381729 330071 1133 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) A
    (tap_bit _ _ H 330071 102 109 ltac:(vm_compute;auto))) as U0.
 rewrite (ReadRoute.bit_value _ _ _ _ U0) in Y330072.
 pose proof (ReadTree.select_bit _ _ H 330071 102 109 177449 (RV.lit 1 1) (RV.lit 1 0)
    _ true false ltac:(vm_compute;reflexivity) (tap_bit _ _ H 177449 66 24 ltac:(vm_compute;auto))
    ltac:(split;[cbn;lia|reflexivity]) ltac:(split;[cbn;lia|reflexivity])) as E.
 rewrite (ReadRoute.bit_value _ _ _ _ E) in Y330072.
 destruct (F 177449);[repeat split;assumption|discriminate].
Qed.
Theorem noissue:F 160117=false -> F 262126=true -> F 262129=true -> F 329871=false.
Proof.
 intros Z V P. destruct (F 329871) eqn:Q;[|reflexivity].
 destruct (sent_path Q) as (_&_&_&_&_&D&_).
 destruct (PipelineFetchInitial.current _ _ H Z) as [_ [M _]]. rewrite V in M.
 apply Z.eqb_eq in P. contradiction (D (eq_trans M P)).
Qed.
Lemma route i:F 329871=true ->
 field_at st 329872 i=cut (val st final_bus) i 1.
Proof.
 intro Y. destruct (sent_path Y) as (A0&B0&C0&D0&E0&_).
  pose proof (tap_bit _ _ H 160081 360 596 ltac:(vm_compute;auto)) as A.
  pose proof (tap_bit _ _ H 160082 360 597 ltac:(vm_compute;auto)) as B.
  pose proof (tap_bit _ _ H 160083 360 598 ltac:(vm_compute;auto)) as C.
  rewrite (PtwRefill.guard _ _ H 329872 391 751 160081 360 596 latch 329864 389 155 i
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) (proj1 ports) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)).
  rewrite A0 in A |- *.
  rewrite (PtwRefill.pass _ _ H U 329864 389 155 160081 381581 329863 122 985 387 271 i
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) A).
  rewrite (PtwRefill.guard _ _ H 329863 387 271 160082 360 597 latch 329849 385 4 i
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) (proj1 ports) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)).
  rewrite B0 in B |- *.
  rewrite (PtwRefill.pass _ _ H U 329849 385 4 160081 381573 329848 122 977 383 842 i
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) A).
  rewrite (PtwRefill.pass _ _ H U 329848 383 842 160082 381572 329847 122 976 381 664 i
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) B).
  rewrite (PtwRefill.guard _ _ H 329847 381 664 160083 360 598 latch 329731 380 517 i
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) (proj1 ports) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)).
  rewrite C0 in C |- *.
  rewrite (PtwRefill.pass _ _ H U 329731 380 517 160081 381494 329730 122 898 378 367 i
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) A).
  rewrite (PtwRefill.pass _ _ H U 329730 378 367 160082 381493 329729 122 897 365 299 i
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) B).
  rewrite (PtwRefill.pass _ _ H U 329729 365 299 160083 381492 329728 122 896 361 3 i
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) C).
  rewrite (through _ _ H 329728 361 3 (node 160114) (Wire 122 (Tap 330096 122 None 246 138)) latch _ i
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;repeat split) (proj1 ports) eq_refl
    ltac:(vm_compute;reflexivity) (tap_bit _ _ H 160114 360 168 ltac:(vm_compute;auto))).

 rewrite D0. change (field_at st 330096 i=cut (val st final_bus) i 1).
 destruct ports as (W&_&_&_&_&T&_).
 rewrite (through _ _ H 330096 246 138 (node 160023) latch final_bus _ i
   ltac:(vm_compute;reflexivity) W T eq_refl ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 160023 124 355 ltac:(vm_compute;auto))).
 now rewrite E0.
Qed.
Lemma valid:F 160117=false -> F 329871=true ->
 PhysicalGuard.read d st 329874 true /\ PhysicalGuard.read d st 330064 true.
Proof.
 intros Z Y.
 destruct (sent_path Y) as (_&_&_&_&G&P&T).
 pose proof (tap_bit _ _ H 160023 124 355 ltac:(vm_compute;auto)) as V. rewrite G in V.
 pose proof (tap_bit _ _ H 177449 66 24 ltac:(vm_compute;auto)) as R. rewrite T in R.
 pose proof (RobFlags.bit_at _ _ H pending (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 ports))))))) as A.
 change (ev d st (tap_expr 1 pending)=value 1 (Z.b2z (cut (word st 330097) 58 1=?1))) in A.
 rewrite (proj2 (Z.eqb_neq _ _) P) in A.
 pose proof (RobFlags.bit_at _ _ H (Tap 330097 60 (Some 59) 119 290) ltac:(vm_compute;repeat constructor;discriminate)) as B.
 change (ev d st (tap_expr 1 (Tap 330097 60 (Some 59) 119 290))=value 1
   (Z.b2z (cut (word st 330097) 59 1=?1))) in B.
 rewrite (proj1 (PipelineFetchInitial.current _ _ H Z)) in B.
 assert (X:PhysicalGuard.read d st 329873 true).
 { pose proof (RobFlags.bit_at _ _ H (Tap 330061 122 (Some 121) 198 181) ltac:(vm_compute;repeat constructor;discriminate)) as W.
   apply (compute _ _ H 329873 1 217 185
    (VExprCond (tap_expr 1 pending) (tap_expr 1 (Tap 330061 122 (Some 121) 198 181))
       (tap_expr 1 (Tap 330097 60 (Some 59) 119 290))) _ ltac:(vm_compute;reflexivity)).
   unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in A,B,W. rewrite A,W,B. reflexivity. }
 split.
 - exact (PtwNext.pass _ _ H U 329874 221 701 160023 381583 329873 8 987 _
     ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) V X).
 - assert (D:PhysicalGuard.read d st 330074 true).
   { apply (compute _ _ H 330074 1 122 278
       (VExprCond (node 177449) (RV.lit 1 1) (tap_expr 1 pending)) _ ltac:(vm_compute;reflexivity)).
     unfold ev,RV.resize,RV.cast,node. cbn [evalExpr]. unfold ev in A. unfold PhysicalGuard.read in R.
     rewrite R,A. reflexivity. }
   pose proof (through_input 330075 124 356 (tap_expr 1 pending) 381731 330074 1135 _
       ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) A D) as K.
   pose proof (PtwNext.pass _ _ H U 330076 129 884 160023 381732 330075 8 1136 _
       ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) V K) as L.
   assert (M:PhysicalGuard.read d st 330062 true).
   { pose proof (RobFlags.bit_at _ _ H (Tap 330061 122 (Some 120) 198 181) ltac:(vm_compute;repeat constructor;discriminate)) as W.
     apply (compute _ _ H 330062 1 217 187
       (VExprCond (tap_expr 1 pending) (tap_expr 1 (Tap 330061 122 (Some 120) 198 181))
         (node 330076)) _ ltac:(vm_compute;reflexivity)).
     unfold ev,RV.resize,RV.cast,node. cbn [evalExpr]. unfold ev in A,W. unfold PhysicalGuard.read in L.
     rewrite A,W,L. reflexivity. }
   exact (PtwNext.pass _ _ H U 330064 221 703 160023 381723 330062 8 1127 _
       ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) V M).
Qed.
Theorem sent:F 160117=false -> F 329871=true ->
 cut (PipelineFetchVpnEdge.payload st) 59 1=1 /\ cut (PipelineFetchVpnEdge.payload st) 58 1=1.
Proof.
 intros Z Y. destruct (valid Z Y) as [A B].
 pose proof (proj2 (proj2 (proj2 (proj2 (proj2 ports))))) as [T _].
 unfold PipelineFetchVpnEdge.payload.
 change (MatchExtract.cut (bitSlice (word st 329872) 62 (62+60)) 59 1=1 /\
    MatchExtract.cut (bitSlice (word st 329872) 62 (62+60)) 58 1=1).
 rewrite !MatchExtract.nested by lia.
 change (field_at st 329872 121=1 /\ field_at st 329872 120=1).
 rewrite (route 121 Y),(route 120 Y).
 rewrite (ArbBus.slice _ _ _ 121 1 (Some (Tap 329874 1 None 221 701)) H T ltac:(lia) ltac:(lia) ltac:(vm_compute;discriminate) eq_refl),
  (ArbBus.slice _ _ _ 120 1 (Some (Tap 330064 1 None 221 703)) H T ltac:(lia) ltac:(lia) ltac:(vm_compute;discriminate) eq_refl).
 exact (conj (proj1 (Z.eqb_eq _ _) (ReadRoute.bit_value _ _ _ _ A))
             (proj1 (Z.eqb_eq _ _) (ReadRoute.bit_value _ _ _ _ B))).
Qed.
End Step.
End PipelineFetchIssue.
